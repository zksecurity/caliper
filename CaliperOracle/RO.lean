import CaliperOracle.Logic
import Caliper.Probability

/-!
# The lazily sampled, programmable random oracle

The random oracle of the prototype (design of record `docs/design/oracles.md` §9, step 9 of
§14): a *stateful randomized* oracle whose hidden state is a partial function table.

* **Interface.** `ROIdx` has two ports. `hash : k → 1` maps a `k`-word input to one word.
  `program : k+1 → 1` takes an input and a value and answers a success flag. `roSpec k`
  records the arities, so a call with the wrong number of words has no `Exec` derivation
  at all (G1).
* **Ideal implementation.** `lazyRO k` keeps a `Table w` (inputs to optional values) as
  hidden state. `hash` answers a cached value if there is one; on a miss it samples a
  uniform word, caches it, and answers it. `program` writes its value only at a *fresh*
  point (flag `1`) and otherwise leaves the table alone (flag `0`). Programs never see the
  table; specifications see it through the hidden-state argument of their assertions.
* **Real implementation.** `realHash H` is a stateless deterministic implementation of the
  same interface from any Lean function `H`; programming always fails. A spec proved
  parametrically in the implementation therefore covers both.
* **Seeded executable version.** `lazyROD k` is the same oracle with its coins in the hidden
  state (an association-list table and a list of unused coins). It is a `DImpl`, so runs can
  be replayed by `decide`. Every seeded step is a possible step of `lazyRO`
  (`lazyROD_support`, lifted to transcripts in `lazyROD_trace_ne_zero`), and a repeated
  hash consumes no coin (`lazyROD_hash_repeat`).

Main results: `lazyRO_lossless`, the general call rules `lazyRO_hash` and `lazyRO_program`,
the exact one-call specifications `lazyRO_consistent` (the table maps the input to the
returned register, nothing else changes, a cached point answers its cached value) and
`lazyRO_program_consistent`, the composable form `lazyRO_hash_extends`, and
`realHash_lossless`/`realHash_consistent`.

The uniform word distribution is defined here as `roUniform` (the same definition as the
tape instance's `uniformPMF`, kept separate so that this module does not depend on the tape
module; `ROReuse.roUniform_eq_uniformPMF` identifies them by `rfl`).
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {w : ℕ}

/-! ## The interface -/

/-- The two ports of the programmable random oracle. -/
inductive ROIdx where
  /-- Evaluate the oracle at a `k`-word input; answers one word. -/
  | hash
  /-- Program the oracle at a `k`-word input with a value (`k + 1` words); answers a flag:
  `1` if the point was fresh and is now set, `0` if it was already defined. -/
  | program
deriving DecidableEq, Repr, Inhabited

/-- The random-oracle interface over `k`-word inputs: `hash : k → 1`, `program : k+1 → 1`. -/
def roSpec (k : ℕ) : OSpec ROIdx where
  dom := fun
    | .hash => k
    | .program => k + 1
  cod := fun _ => 1

@[simp] theorem roSpec_dom_hash (k : ℕ) : (roSpec k).dom .hash = k := rfl
@[simp] theorem roSpec_dom_program (k : ℕ) : (roSpec k).dom .program = k + 1 := rfl
@[simp] theorem roSpec_cod (k : ℕ) (o : ROIdx) : (roSpec k).cod o = 1 := rfl

/-- The RO interface has bounded arity, so every admissible table is honest for it
(`OCost.Admissible.admissibleFor`). -/
theorem roSpec_maxArity (k : ℕ) : (roSpec k).MaxArity (k + 2) := by
  intro o; cases o <;> simp

/-! ## Uniform words -/

/-- The uniform distribution on `w`-bit words: `Caliper.uniformWord` as a PMF. -/
noncomputable def roUniform (w : ℕ) : PMF (Word w) := (Caliper.uniformWord w).toPMF

theorem roUniform_apply (v : Word w) : roUniform w v = ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [roUniform, MeasureTheory.Measure.toPMF_apply, Caliper.uniformWord_singleton]

/-- Every word has positive probability. -/
@[simp] theorem roUniform_support : (roUniform w).support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, roUniform_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-! ## Tables -/

/-- The hidden state of the lazy random oracle: the points defined so far. -/
abbrev Table (w : ℕ) := List (Word w) → Option (Word w)

/-- The empty table: nothing sampled or programmed yet. -/
def Table.empty : Table w := fun _ => none

/-- `T` extends `T₀`: every point defined in `T₀` is defined in `T` with the same value. -/
def Table.Extends (T₀ T : Table w) : Prop := ∀ x v, T₀ x = some v → T x = some v

theorem Table.Extends.refl (T : Table w) : Table.Extends T T := fun _ _ h => h

theorem Table.Extends.trans {T₀ T₁ T₂ : Table w} (h₁ : Table.Extends T₀ T₁)
    (h₂ : Table.Extends T₁ T₂) : Table.Extends T₀ T₂ := fun x v h => h₂ x v (h₁ x v h)

/-- Every table extends the empty one. -/
theorem Table.extends_empty (T : Table w) : Table.Extends Table.empty T :=
  fun _ _ h => by cases h

/-- Setting a fresh point extends a table. -/
theorem Table.extends_update_of_none {T : Table w} {x : List (Word w)} (h : T x = none)
    (v : Word w) : Table.Extends T (Function.update T x (some v)) := by
  intro y u hy
  by_cases hyx : y = x
  · subst hyx; rw [h] at hy; cases hy
  · rw [Function.update_of_ne hyx]; exact hy

/-! ## The lazy programmable random oracle -/

/-- **The lazily sampled programmable random oracle** over `k`-word inputs.
* `hash x`: a cached value if `x` is defined; otherwise a fresh uniform word, which is
  cached.
* `program (x ++ [v])`: the key is the first `k` words, the value word `k`. A fresh key is
  set to `v` with flag `1`; a defined key is left alone with flag `0`. A call too short to
  carry a value aborts (it has no `Exec` derivation anyway, since `Exec` enforces the
  interface's arity `k + 1`). -/
noncomputable def lazyRO (k : ℕ) : Impl ROIdx (Table w) w
  | .hash, x, T =>
    match T x with
    | some y => PMF.pure (some ([y], T))
    | none => (roUniform w).map fun y => some ([y], Function.update T x (some y))
  | .program, x, T =>
    match x[k]? with
    | none => PMF.pure none
    | some v =>
      match T (x.take k) with
      | some _ => PMF.pure (some ([0], T))
      | none => PMF.pure (some ([1], Function.update T (x.take k) (some v)))

/-- What a hash call can do: answer one word `v`, after which the table is the old one with
`x ↦ v`, and `v` is the cached value if there was one. -/
theorem lazyRO_hash_support {k : ℕ} {x : List (Word w)} {T : Table w}
    {z : Option (List (Word w) × Table w)} (h : z ∈ (lazyRO k .hash x T).support) :
    ∃ v, z = some ([v], Function.update T x (some v)) ∧ ∀ u, T x = some u → v = u := by
  simp only [lazyRO] at h
  split at h
  · rename_i y hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    refine ⟨y, ?_, fun u hu => Option.some.inj (hy.symm.trans hu)⟩
    rw [Function.update_eq_self_iff.mpr hy.symm]
  · rename_i hy
    rw [PMF.support_map] at h
    obtain ⟨y, -, rfl⟩ := h
    exact ⟨y, rfl, fun u hu => by rw [hy] at hu; cases hu⟩

/-- What a program call can do: abort on a call too short to carry a value; otherwise set
a fresh key (flag `1`) or leave a defined one alone (flag `0`). -/
theorem lazyRO_program_support {k : ℕ} {x : List (Word w)} {T : Table w}
    {z : Option (List (Word w) × Table w)} (h : z ∈ (lazyRO k .program x T).support) :
    (x[k]? = none ∧ z = none) ∨
    ∃ v, x[k]? = some v ∧
      ((T (x.take k) = none ∧ z = some ([1], Function.update T (x.take k) (some v))) ∨
       (T (x.take k) ≠ none ∧ z = some ([0], T))) := by
  simp only [lazyRO] at h
  split at h
  · rename_i hx
    rw [PMF.support_pure, Set.mem_singleton_iff] at h
    exact Or.inl ⟨hx, h⟩
  · rename_i v hx
    refine Or.inr ⟨v, hx, ?_⟩
    split at h
    · rename_i u hu
      rw [PMF.support_pure, Set.mem_singleton_iff] at h
      exact Or.inr ⟨by rw [hu]; exact Option.some_ne_none u, h⟩
    · rename_i hu
      rw [PMF.support_pure, Set.mem_singleton_iff] at h
      exact Or.inl ⟨hu, h⟩

/-- Losslessness from the support: no abort and only well-shaped answers on well-formed
calls. -/
private theorem lossless_of_support {ι σ : Type} {S : OSpec ι} {I : Impl ι σ w}
    (h : ∀ o x st, x.length = S.dom o → ∀ z ∈ (I o x st).support,
      ∃ a st', z = some (a, st') ∧ a.length = S.cod o) : I.Lossless S := by
  classical
  intro o x st hx
  have h1 : ∀ a st', I o x st (some (a, st')) * ind (a.length = S.cod o) =
      I o x st (some (a, st')) := by
    intro a st'
    by_cases h0 : I o x st (some (a, st')) = 0
    · simp [h0]
    · obtain ⟨a', st'', hz, hl⟩ := h o x st hx _ ((PMF.mem_support_iff _ _).mpr h0)
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      simp [hl]
  simp only [h1]
  have hnone : I o x st none = 0 := by
    by_contra h0
    obtain ⟨a, st', hz, -⟩ := h o x st hx none ((PMF.mem_support_iff _ _).mpr h0)
    cases hz
  rw [← tsum_prod (f := fun a st' => I o x st (some (a, st')))]
  calc ∑' p : List (Word w) × σ, I o x st (some (p.1, p.2))
      = ∑' p : List (Word w) × σ, I o x st (some p) := rfl
    _ = ∑' z, I o x st z := (Option.some_injective _).tsum_eq (by
        intro z hz
        cases z with
        | none => exact absurd hnone hz
        | some p => exact ⟨p, rfl⟩)
    _ = 1 := PMF.tsum_coe _

/-- **The lazy random oracle is lossless**: every well-formed call answers one word,
almost surely. -/
theorem lazyRO_lossless (k : ℕ) : (lazyRO (w := w) k).Lossless (roSpec k) := by
  refine lossless_of_support fun o x T hx z hz => ?_
  cases o with
  | hash =>
    obtain ⟨v, rfl, -⟩ := lazyRO_hash_support hz
    exact ⟨_, _, rfl, rfl⟩
  | program =>
    have hk : k < x.length := by simp only [roSpec_dom_program] at hx; omega
    rcases lazyRO_program_support hz with ⟨hn, -⟩ | ⟨v, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · rw [List.getElem?_eq_getElem hk] at hn; cases hn
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩

/-! ## Call rules -/

/-- **The hash rule** (weakest-precondition form): one hash call establishes `Q` if `Q`
holds for every answer `v` consistent with the cache, in the state with `dst := v` and the
table with `x ↦ v`, where `x` is the input read from `srcs`. -/
theorem lazyRO_hash {k : ℕ} {C : OCost ROIdx} {P Q : State w → Table w → Prop} {dst : Reg}
    {srcs : List Reg} (hk : srcs.length = k)
    (hQ : ∀ s T, P s T → ∀ v : Word w, (∀ u, T (srcs.map s.regs) = some u → v = u) →
      Q (s.setReg dst v) (Function.update T (srcs.map s.regs) (some v))) :
    ProbTriple (roSpec k) (lazyRO k) C P (.query .hash [dst] srcs) Q (C.query .hash) 0 0 := by
  refine ProbTriple.query_of_lossless (lazyRO_lossless k) hk rfl (List.nodup_singleton dst) ?_
  intro s T hP a T' ha _
  obtain ⟨v, hz, hv⟩ := lazyRO_hash_support ((PMF.mem_support_iff _ _).mpr ha)
  simp only [Option.some.injEq, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  simpa using hQ s T hP v hv

/-- **Hash consistency.** After one hash call on input `x`, the table maps `x` to the
returned register value, every other point is unchanged, and if `x` was already defined
the answer is its cached value. The input is a ghost `x`, so `dst` may be among `srcs`. -/
theorem lazyRO_consistent {k : ℕ} (C : OCost ROIdx) {dst : Reg} {srcs : List Reg}
    (hk : srcs.length = k) (x : List (Word w)) (T₀ : Table w) :
    ProbTriple (roSpec k) (lazyRO k) C (fun s T => srcs.map s.regs = x ∧ T = T₀)
      (.query .hash [dst] srcs)
      (fun s T => T x = some (s.regs dst) ∧ (∀ y, y ≠ x → T y = T₀ y) ∧
        ∀ u, T₀ x = some u → s.regs dst = u)
      (C.query .hash) 0 0 :=
  lazyRO_hash hk fun s T ⟨hx, hT⟩ v hv => by
    subst hx hT
    exact ⟨by simp, fun y hy => Function.update_of_ne hy _ _,
      fun u hu => by simpa using hv u hu⟩

/-- **Hash consistency, composable form.** If the table extends `T₀` before the call, it
still does afterwards, and it maps the (unclobbered) input to the returned value. With
`T₀ := Table.empty` the precondition is trivial (`Table.extends_empty`); chaining calls
with `T₀` the table so far threads the "earlier answers stay fixed" invariant. -/
theorem lazyRO_hash_extends {k : ℕ} (C : OCost ROIdx) {dst : Reg} {srcs : List Reg}
    (hk : srcs.length = k) (hds : dst ∉ srcs) (T₀ : Table w) :
    ProbTriple (roSpec k) (lazyRO k) C (fun _ T => Table.Extends T₀ T)
      (.query .hash [dst] srcs)
      (fun s T => T (srcs.map s.regs) = some (s.regs dst) ∧ Table.Extends T₀ T)
      (C.query .hash) 0 0 :=
  lazyRO_hash hk fun s T hT v hv => by
    have hregs : srcs.map (s.setReg dst v).regs = srcs.map s.regs :=
      List.map_congr_left fun r hr => regs_setReg_ne _ _ fun h => hds (h ▸ hr)
    refine ⟨by rw [hregs]; simp, fun y u hy => ?_⟩
    have hTy := hT y u hy
    by_cases hyx : y = srcs.map s.regs
    · subst hyx; simp [hv u hTy]
    · rw [Function.update_of_ne hyx]; exact hTy

/-- **The program rule** (weakest-precondition form): programming input `srcs` with the
value in `vr` establishes `Q` if `Q` holds after a successful write (fresh key, flag `1`)
and after a refused one (defined key, flag `0`, table unchanged). -/
theorem lazyRO_program {k : ℕ} {C : OCost ROIdx} {P Q : State w → Table w → Prop}
    {dst vr : Reg} {srcs : List Reg} (hk : srcs.length = k)
    (hQ : ∀ s T, P s T →
      (T (srcs.map s.regs) = none →
        Q (s.setReg dst 1) (Function.update T (srcs.map s.regs) (some (s.regs vr)))) ∧
      (T (srcs.map s.regs) ≠ none → Q (s.setReg dst 0) T)) :
    ProbTriple (roSpec k) (lazyRO k) C P (.query .program [dst] (srcs ++ [vr])) Q
      (C.query .program) 0 0 := by
  refine ProbTriple.query_of_lossless (lazyRO_lossless k) (by simp [hk]) rfl
    (List.nodup_singleton dst) ?_
  intro s T hP a T' ha _
  have htake : ((srcs ++ [vr]).map s.regs).take k = srcs.map s.regs := by
    rw [List.map_append, ← hk, ← List.length_map (f := s.regs), List.take_left']
    rfl
  have hget : ((srcs ++ [vr]).map s.regs)[k]? = some (s.regs vr) := by
    rw [List.map_append, List.getElem?_append_right (by simp [hk])]
    simp [hk]
  rcases lazyRO_program_support ((PMF.mem_support_iff _ _).mpr ha) with
    ⟨hn, -⟩ | ⟨v, hv, h⟩
  · rw [hget] at hn; cases hn
  · rw [hget, Option.some.injEq] at hv
    subst hv
    rw [htake] at h
    rcases h with ⟨hT, hz⟩ | ⟨hT, hz⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      simpa using (hQ s T hP).1 hT
    · simp only [Option.some.injEq, Prod.mk.injEq] at hz
      rw [hz.1, hz.2]
      simpa using (hQ s T hP).2 hT

/-- **Programming consistency.** Programming the ghost input `x` with the ghost value `v`
either succeeds (the key was fresh; flag `1`; the table is the old one with `x ↦ v`) or is
refused (the key was defined; flag `0`; the table is unchanged). Either way no previously
defined point changes. -/
theorem lazyRO_program_consistent {k : ℕ} (C : OCost ROIdx) {dst vr : Reg}
    {srcs : List Reg} (hk : srcs.length = k) (x : List (Word w)) (v : Word w)
    (T₀ : Table w) :
    ProbTriple (roSpec k) (lazyRO k) C
      (fun s T => srcs.map s.regs = x ∧ s.regs vr = v ∧ T = T₀)
      (.query .program [dst] (srcs ++ [vr]))
      (fun s T => (T₀ x = none ∧ s.regs dst = 1 ∧ T = Function.update T₀ x (some v)) ∨
        (T₀ x ≠ none ∧ s.regs dst = 0 ∧ T = T₀))
      (C.query .program) 0 0 :=
  lazyRO_program hk fun s T ⟨hx, hv, hT⟩ => by
    subst hx hv hT
    exact ⟨fun h => Or.inl ⟨h, by simp, rfl⟩, fun h => Or.inr ⟨h, by simp, rfl⟩⟩

/-- After programming, the table extends the old one: programming never overwrites. -/
theorem lazyRO_program_extends {k : ℕ} (C : OCost ROIdx) {dst vr : Reg} {srcs : List Reg}
    (hk : srcs.length = k) (T₀ : Table w) :
    ProbTriple (roSpec k) (lazyRO k) C (fun _ T => Table.Extends T₀ T)
      (.query .program [dst] (srcs ++ [vr])) (fun _ T => Table.Extends T₀ T)
      (C.query .program) 0 0 :=
  lazyRO_program hk fun _ _ hT =>
    ⟨fun h => hT.trans (Table.extends_update_of_none h _), fun _ => hT⟩

/-! ## A real hash function -/

/-- **A real hash function** as a stateless deterministic implementation of the same
interface. Programming is impossible: it always answers the failure flag `0`. -/
def realHash (H : List (Word w) → Word w) : DImpl ROIdx Unit w
  | .hash, x, _ => some ([H x], ())
  | .program, _, _ => some ([0], ())

theorem realHash_lossless (H : List (Word w) → Word w) (k : ℕ) :
    (realHash H).toImpl.Lossless (roSpec k) :=
  DImpl.toImpl_lossless fun o _ _ _ => by cases o <;> exact ⟨_, _, rfl, rfl⟩

/-- A real hash call writes `H` of the input. -/
theorem realHash_consistent {k : ℕ} (C : OCost ROIdx) (H : List (Word w) → Word w)
    {dst : Reg} {srcs : List Reg} (hk : srcs.length = k) (x : List (Word w)) :
    ProbTriple (roSpec k) (realHash H).toImpl C (fun s _ => srcs.map s.regs = x)
      (.query .hash [dst] srcs) (fun s _ => s.regs dst = H x) (C.query .hash) 0 0 := by
  refine ProbTriple.query_of_lossless (realHash_lossless H k) hk rfl
    (List.nodup_singleton dst) ?_
  intro s _ hx a st' ha _
  simp only [DImpl.toImpl, realHash, PMF.pure_apply] at ha
  have : (a, st') = ([H (srcs.map s.regs)], ()) := by
    by_contra hne
    exact ha (ite_eq_right fun h => absurd (Option.some.inj h) hne)
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, -⟩ := this
  simp [hx]

/-! ## A seeded executable lazy random oracle -/

/-- The executable table: an association list, newest entry first. -/
abbrev ROLog (w : ℕ) := List (List (Word w) × Word w)

/-- The table an association list denotes. -/
def ROLog.table (L : ROLog w) : Table w := fun x => L.lookup x

@[simp] theorem ROLog.table_nil : ROLog.table ([] : ROLog w) = Table.empty := rfl

/-- Prepending an entry is updating the denoted table. -/
theorem ROLog.table_cons (L : ROLog w) (x : List (Word w)) (v : Word w) :
    ROLog.table ((x, v) :: L) = Function.update (ROLog.table L) x (some v) := by
  funext y
  by_cases h : y = x
  · subst h; simp [ROLog.table]
  · have hb : (y == x) = false := by simpa using h
    simp [ROLog.table, List.lookup_cons, hb, Function.update_of_ne h]

/-- **The lazy random oracle with its coins in the hidden state**: an association-list
table and the list of unused coins. A hash miss consumes the next coin (and aborts when
none is left); a hash hit and every program call consume none. Executable, so its runs
replay by `decide`. -/
def lazyROD (k : ℕ) : DImpl ROIdx (ROLog w × List (Word w)) w
  | .hash, x, (L, cs) =>
    match L.lookup x with
    | some y => some ([y], (L, cs))
    | none =>
      match cs with
      | [] => none
      | c :: cs => some ([c], ((x, c) :: L, cs))
  | .program, x, (L, cs) =>
    match x[k]? with
    | none => none
    | some v =>
      match L.lookup (x.take k) with
      | some _ => some ([0], (L, cs))
      | none => some ([1], ((x.take k, v) :: L, cs))

theorem lazyROD_hash_hit {k : ℕ} {L : ROLog w} {x : List (Word w)} {y : Word w}
    (cs : List (Word w)) (h : L.lookup x = some y) :
    lazyROD k .hash x (L, cs) = some ([y], (L, cs)) := by
  simp [lazyROD, h]

theorem lazyROD_hash_miss {k : ℕ} {L : ROLog w} {x : List (Word w)} (c : Word w)
    (cs : List (Word w)) (h : L.lookup x = none) :
    lazyROD k .hash x (L, c :: cs) = some ([c], ((x, c) :: L, cs)) := by
  simp [lazyROD, h]

theorem lazyROD_hash_exhausted {k : ℕ} {L : ROLog w} {x : List (Word w)}
    (h : L.lookup x = none) : lazyROD k .hash x (L, []) = none := by
  simp [lazyROD, h]

/-- **A repeated hash consumes no coin**: asking the same input again answers the same
word and leaves the whole hidden state, coins included, unchanged. -/
theorem lazyROD_hash_repeat {k : ℕ} {x : List (Word w)} {st st₁ : ROLog w × List (Word w)}
    {a : List (Word w)} (h : lazyROD k .hash x st = some (a, st₁)) :
    lazyROD k .hash x st₁ = some (a, st₁) := by
  obtain ⟨L, cs⟩ := st
  cases hl : L.lookup x with
  | some y =>
    rw [lazyROD_hash_hit cs hl, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact lazyROD_hash_hit cs hl
  | none =>
    cases cs with
    | nil => rw [lazyROD_hash_exhausted hl] at h; cases h
    | cons c cs =>
      rw [lazyROD_hash_miss c cs hl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact lazyROD_hash_hit cs (by simp)

/-- Programming consumes no coin. -/
theorem lazyROD_program_coins {k : ℕ} {x : List (Word w)} {L L' : ROLog w}
    {cs cs' : List (Word w)} {a : List (Word w)}
    (h : lazyROD k .program x (L, cs) = some (a, (L', cs'))) : cs' = cs := by
  simp only [lazyROD] at h
  split at h
  · cases h
  · split at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.2.symm

/-- **Every seeded step is a possible step of the lazy random oracle**, on the denoted
tables. -/
theorem lazyROD_support {k : ℕ} {o : ROIdx} {x : List (Word w)} {L L' : ROLog w}
    {cs cs' : List (Word w)} {a : List (Word w)}
    (h : lazyROD k o x (L, cs) = some (a, (L', cs'))) :
    some (a, L'.table) ∈ (lazyRO k o x L.table).support := by
  cases o with
  | hash =>
    cases hl : L.lookup x with
    | some y =>
      rw [lazyROD_hash_hit cs hl, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have ht : L.table x = some y := hl
      simp [lazyRO, ht]
    | none =>
      cases cs with
      | nil => rw [lazyROD_hash_exhausted hl] at h; cases h
      | cons c cs =>
        rw [lazyROD_hash_miss c cs hl, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht : L.table x = none := hl
        simp only [lazyRO, ht, PMF.support_map, roUniform_support, Set.image_univ]
        exact ⟨c, by rw [ROLog.table_cons]⟩
  | program =>
    simp only [lazyROD] at h
    split at h
    · cases h
    · rename_i v hv
      split at h
      · rename_i u hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht : L.table (x.take k) = some u := hu
        simp [lazyRO, hv, ht]
      · rename_i hu
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht : L.table (x.take k) = none := hu
        simp [lazyRO, hv, ht, ROLog.table_cons]

/-- **Seeded runs are possible runs**: a transcript the seeded oracle replays has positive
weight under the lazy random oracle, between the denoted tables. -/
theorem lazyROD_trace_ne_zero {k : ℕ} {τ : Transcript ROIdx w} {L L' : ROLog w}
    {cs cs' : List (Word w)} (h : (lazyROD k).replay (L, cs) τ = some (L', cs')) :
    trace (lazyRO k) L.table τ L'.table ≠ 0 := by
  classical
  induction τ generalizing L cs with
  | nil =>
    simp only [DImpl.replay_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons q τ ih =>
    rw [DImpl.replay_cons] at h
    rcases hq : lazyROD k q.o q.arg (L, cs) with _ | ⟨a, L₁, cs₁⟩
    · rw [hq] at h; cases h
    · rw [hq] at h
      dsimp only at h
      split at h
      · rename_i ha
        subst ha
        rw [trace_cons]
        intro h0
        have h1 := (tsum_eq_zero_iff.mp h0) L₁.table
        exact mul_ne_zero ((PMF.mem_support_iff _ _).mp (lazyROD_support hq)) (ih h) h1
      · cases h

/-! ### Demos -/

/-- Two hashes of the same input and one of a fresh input: the repeat is answered from the
log, so only two coins are consumed and `11` is left. -/
example : (lazyROD (w := 8) 1).replay ([], [5, 9, 11])
    [⟨.hash, [3], [5]⟩, ⟨.hash, [3], [5]⟩, ⟨.hash, [4], [9]⟩] =
      some ([([4], 9), ([3], 5)], [11]) := by decide

/-- A repeated hash consumes exactly one coin in total. -/
example : (lazyROD (w := 8) 1).replay ([], [5, 9])
    [⟨.hash, [3], [5]⟩, ⟨.hash, [3], [5]⟩] = some ([([3], 5)], [9]) := by decide

/-- The repeat must give the cached answer: a different answer does not replay. -/
example : (lazyROD (w := 8) 1).replay ([], [5, 9])
    [⟨.hash, [3], [5]⟩, ⟨.hash, [3], [9]⟩] = none := by decide

/-- Programming a fresh point succeeds, a second programming is refused, and a later hash
returns the programmed value without consuming a coin. -/
example : (lazyROD (w := 8) 1).replay ([], [5])
    [⟨.program, [3, 7], [1]⟩, ⟨.program, [3, 8], [0]⟩, ⟨.hash, [3], [7]⟩] =
      some ([([3], 7)], [5]) := by decide

/-- The same run, as a transcript weight of one under the seeded oracle. -/
example : trace (lazyROD (w := 8) 1).toImpl ([], [5, 9])
    [⟨.hash, [3], [5]⟩, ⟨.hash, [3], [5]⟩] ([([3], 5)], [9]) = 1 :=
  (trace_toImpl_eq_one_iff _ _ _ _).mpr (by decide)

end Caliper.Oracle
