import Caliper.Tape

/-!
# Upper-bound Hoare triples

`Triple S C P c Q T D M` is total correctness with resource *upper bounds* for the
query-free behaviour of `c`: from any state satisfying `P`, the statement terminates
without calling an oracle and is memory-safe, an `Exec` derivation with the empty
transcript existing, the result satisfies `Q`, and

* time `t ≤ T`,
* net live-memory change `d ≤ D` (signed: freeing gives memory back),
* peak live-memory growth `p ≤ M`.

The empty transcript makes the interface irrelevant (`Triple.respec`), so deterministic
library code is written and specified generically in the port type `ι` and used
unchanged in every oracle world, with no renaming (`Triple.mapO` covers code that was
renamed anyway). Code that calls oracles is specified by `TripleD S C H`, against a
deterministic stateful implementation `H` (a fixed tape `tapeD tape`, a real hash, an
adversary strategy with replayed coins) whose hidden state the assertions may read;
`TripleD.of_triple` embeds query-free specifications into it. Randomized implementations
are the subject of the probabilistic logic.

Live memory is the sum of reserved capacities: only the alloc instructions
(`memAlloc`/`memAllocI`) charge and only `memFree` credits; push/pop move the fill
level inside capacity already paid for, and oracle calls are memory-neutral. Allocation
time is charged per word (`C.memAlloc + cap * C.allocPerWord`), so the alloc time rules
carry a capacity bound; for the dynamic `memAlloc` the caller must bound the requested
capacity. Bounding the *pair* (net, peak) is what makes reuse compose: sequencing peaks as
`max M₁ (D₁ + M₂)` means an alloc…free block (net 0, via `memFree'`) contributes its
peak once, not once per occurrence, and `whileNZ_measure` gives loops whose iteration
net is `≤ 0` a peak bound independent of the trip count.

Bounds are `≤` throughout, so specs stay simple and weakening is free. The rules are
the complete proof system used by the examples: one rule per instruction, with the
memory-safety obligations sitting in `memLoad`/`memStore` (index in range) and
`memPush` (free capacity), plus `seq`/`conseq`/`ifNZ`, the measure-indexed loop
rule, and decidable-side-condition frame rules replacing separation logic. `TripleD` has
the same structural rules plus the call rule `TripleD.query` (and `TripleD.rand` for a
fixed tape).

Time and memory are also *independently* provable: `TimeTriple` bounds only the
running time, `SpaceTriple` only the (net, peak) memory pair, each with the full
rule set, so neither proof carries the other's algebra. Since the machine is
deterministic on query-free runs the two judgments recombine into a full `Triple`
(`TimeTriple.and_space`).
-/

namespace Caliper

variable {ι κ σ : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

/-- Total-correctness triple for the query-free behaviour of `c`, with time bound `T`,
net-memory bound `D` and peak-memory bound `M`. -/
def Triple (S : OSpec ι) (C : CostModel) (P : State w → Prop) (c : Stmt ι w)
    (Q : State w → Prop) (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s, P s → ∃ s' t d p, Exec S C c s [] s' t d p ∧ Q s' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M

namespace Triple

/-- The interface is irrelevant to a triple: its runs call no oracle. -/
theorem respec {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) (S' : OSpec ι) : Triple S' C P c Q T D M := by
  intro s hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hp⟩ := h s hs
  exact ⟨s', t, d, p, he.respec rfl S', hq, ht, hd, hp⟩

/-- Reuse a triple after renaming the ports, in any interface. -/
theorem mapO {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) (e : ι → κ) (S' : OSpec κ) :
    Triple S' C P (c.mapO e) Q T D M := by
  intro s hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hp⟩ := h s hs
  exact ⟨s', t, d, p, he.mapO_nil e S', hq, ht, hd, hp⟩

/-- A triple of a renamed program is a triple of the original. -/
theorem of_mapO {S' : OSpec κ} {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    {e : ι → κ} (h : Triple S' C P (c.mapO e) Q T D M) (S : OSpec ι) :
    Triple S C P c Q T D M := by
  intro s hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hp⟩ := h s hs
  exact ⟨s', t, d, p, he.of_mapO_nil S, hq, ht, hd, hp⟩

/-- Consequence: strengthen the precondition, weaken the postcondition, raise the
bounds. This is why proving `≤` bounds beats proving exact costs: bounds compose
without case splits. -/
theorem conseq {P P' Q Q' : State w → Prop} {c : Stmt ι w} {T T' : ℕ} {D D' M M' : ℤ}
    (h : Triple S C P c Q T D M) (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s)
    (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') : Triple S C P' c Q' T' D' M' := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, ht, hd, hp⟩ := h s (hP s hs)
  exact ⟨s', t, d, p, hexec, hQ s' hq, ht.trans hT, hd.trans hD, hp.trans hM⟩

theorem weaken {P Q : State w → Prop} {c : Stmt ι w} {T T' : ℕ} {D D' M M' : ℤ}
    (h : Triple S C P c Q T D M) (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') :
    Triple S C P c Q T' D' M' :=
  h.conseq (fun _ => id) (fun _ => id) hT hD hM

protected theorem skip {P Q : State w → Prop} (h : ∀ s, P s → Q s) :
    Triple S C P (.skip : Stmt ι w) Q 0 0 0 :=
  fun s hs => ⟨s, 0, 0, 0, .skip, h s hs, le_refl _, le_refl _, le_refl _⟩

protected theorem seq {P R Q : State w → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℕ}
    {D₁ M₁ D₂ M₂ : ℤ}
    (h₁ : Triple S C P c₁ R T₁ D₁ M₁) (h₂ : Triple S C R c₂ Q T₂ D₂ M₂) :
    Triple S C P (c₁ ;; c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂)) := by
  intro s hs
  obtain ⟨s₁, t₁, d₁, p₁, he₁, hr, ht₁, hd₁, hp₁⟩ := h₁ s hs
  obtain ⟨s₂, t₂, d₂, p₂, he₂, hq, ht₂, hd₂, hp₂⟩ := h₂ s₁ hr
  exact ⟨s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂), he₁.seq_nil he₂, hq,
    Nat.add_le_add ht₁ ht₂, by omega, by omega⟩

/-! ### Instruction rules

Each takes the "forward" form: the precondition must imply the postcondition of the
updated state. Chained with `seq` these give a weakest-precondition-style calculation.
There is no rule for `query`: a call never has the empty transcript (see
`TripleD.query`). -/

protected theorem imm {P Q : State w → Prop} {d : Reg} {v : Word w}
    (h : ∀ s, P s → Q (s.setReg d v)) : Triple S C P (.imm d v) Q C.imm 0 0 :=
  fun s hs => ⟨_, _, _, _, .imm, h s hs, le_refl _, le_refl _, le_refl _⟩

protected theorem mov {P Q : State w → Prop} {d a : Reg}
    (h : ∀ s, P s → Q (s.setReg d (s.regs a))) : Triple S C P (.mov d a) Q C.mov 0 0 :=
  fun s hs => ⟨_, _, _, _, .mov, h s hs, le_refl _, le_refl _, le_refl _⟩

protected theorem un {P Q : State w → Prop} {op : UnOp} {d a : Reg}
    (h : ∀ s, P s → Q (s.setReg d (op.eval (s.regs a)))) :
    Triple S C P (.un op d a) Q (C.un op) 0 0 :=
  fun s hs => ⟨_, _, _, _, .un, h s hs, le_refl _, le_refl _, le_refl _⟩

protected theorem bin {P Q : State w → Prop} {op : BinOp} {d a b : Reg}
    (h : ∀ s, P s → Q (s.setReg d (op.eval (s.regs a) (s.regs b)))) :
    Triple S C P (.bin op d a b) Q (C.bin op) 0 0 :=
  fun s hs => ⟨_, _, _, _, .bin, h s hs, le_refl _, le_refl _, le_refl _⟩

/-- Reserve capacity (dynamic). The caller supplies an upper bound `N` on the
*requested capacity*, the register value, which bounds both the memory charge
(`newCap - oldCap ≤ newCap ≤ N`, capacities being nonnegative) and the
data-dependent time charge `C.memAlloc + newCap * C.allocPerWord ≤
C.memAlloc + N * C.allocPerWord`. -/
protected theorem memAlloc {P Q : State w → Prop} {b : BufId} {n : Reg} {N : ℕ}
    (h : ∀ s, P s → (s.regs n).toNat ≤ N ∧ Q (s.allocBuf b (s.regs n).toNat)) :
    Triple S C P (.memAlloc b n : Stmt ι w) Q (C.memAlloc + N * C.allocPerWord) N N := by
  intro s hs
  obtain ⟨hN, hq⟩ := h s hs
  refine ⟨_, _, _, _, .memAlloc, hq, ?_, by omega, by omega⟩
  have := Nat.mul_le_mul_right C.allocPerWord hN
  omega

/-- Reserve capacity (immediate): the syntactic capacity `n` prices both time
(exactly) and memory (as a bound, the old capacity being unknown but
nonnegative). -/
protected theorem memAllocI {P Q : State w → Prop} {b : BufId} {n : ℕ}
    (h : ∀ s, P s → Q (s.allocBuf b n)) :
    Triple S C P (.memAllocI b n : Stmt ι w) Q (C.memAlloc + n * C.allocPerWord) n n :=
  fun s hs => ⟨_, _, _, _, .memAllocI, h s hs, le_refl _, by omega, by omega⟩

/-- Free a buffer: never charges memory. -/
protected theorem memFree {P Q : State w → Prop} {b : BufId}
    (h : ∀ s, P s → Q (s.allocBuf b 0)) :
    Triple S C P (.memFree b : Stmt ι w) Q C.memFree 0 0 :=
  fun s hs => ⟨_, _, _, _, .memFree, h s hs, le_refl _, by omega, le_refl _⟩

/-- Free with a known lower bound `K` on the capacity being released: credits `-K`.
This is the rule that makes an alloc…free block's net vanish. -/
protected theorem memFree' {P Q : State w → Prop} {b : BufId} {K : ℕ}
    (h : ∀ s, P s → K ≤ s.caps b ∧ Q (s.allocBuf b 0)) :
    Triple S C P (.memFree b : Stmt ι w) Q C.memFree (-(K : ℤ)) 0 := by
  intro s hs
  obtain ⟨hK, hq⟩ := h s hs
  exact ⟨_, _, _, _, .memFree, hq, le_refl _, by omega, le_refl _⟩

protected theorem memLen {P Q : State w → Prop} {d : Reg} {b : BufId}
    (h : ∀ s, P s → Q (s.setReg d (BitVec.ofNat w (s.bufs b).size))) :
    Triple S C P (.memLen d b : Stmt ι w) Q C.memLen 0 0 :=
  fun s hs => ⟨_, _, _, _, .memLen, h s hs, le_refl _, le_refl _, le_refl _⟩

/-- The in-range obligation `hlt` is the memory-safety proof; there is no rule for the
out-of-range case, so a completed triple entails safety. -/
protected theorem memLoad {P Q : State w → Prop} {d : Reg} {b : BufId} {i : Reg}
    (h : ∀ s, P s → ∃ hlt : (s.regs i).toNat < (s.bufs b).size,
      Q (s.setReg d (s.bufs b)[(s.regs i).toNat])) :
    Triple S C P (.memLoad d b i : Stmt ι w) Q C.memLoad 0 0 := by
  intro s hs
  obtain ⟨hlt, hq⟩ := h s hs
  exact ⟨_, _, _, _, .memLoad hlt, hq, le_refl _, le_refl _, le_refl _⟩

protected theorem memStore {P Q : State w → Prop} {b : BufId} {i src : Reg}
    (h : ∀ s, P s → ∃ hlt : (s.regs i).toNat < (s.bufs b).size,
      Q (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) hlt))) :
    Triple S C P (.memStore b i src : Stmt ι w) Q C.memStore 0 0 := by
  intro s hs
  obtain ⟨hlt, hq⟩ := h s hs
  exact ⟨_, _, _, _, .memStore hlt, hq, le_refl _, le_refl _, le_refl _⟩

/-- Push demands free capacity (`size < cap`), the second memory-safety obligation
and what makes push worst-case unit time. Memory-neutral: the word was charged at
`memAlloc`. -/
protected theorem memPush {P Q : State w → Prop} {b : BufId} {src : Reg}
    (h : ∀ s, P s → (s.bufs b).size < s.caps b
      ∧ Q (s.setBuf b ((s.bufs b).push (s.regs src)))) :
    Triple S C P (.memPush b src : Stmt ι w) Q C.memPush 0 0 := by
  intro s hs
  obtain ⟨hcap, hq⟩ := h s hs
  exact ⟨_, _, _, _, .memPush hcap, hq, le_refl _, le_refl _, le_refl _⟩

/-- Pop keeps the capacity: memory-neutral. -/
protected theorem memPop {P Q : State w → Prop} {b : BufId}
    (h : ∀ s, P s → Q (s.setBuf b (s.bufs b).pop)) :
    Triple S C P (.memPop b : Stmt ι w) Q C.memPop 0 0 :=
  fun s hs => ⟨_, _, _, _, .memPop, h s hs, le_refl _, le_refl _, le_refl _⟩

protected theorem ifNZ {P Q : State w → Prop} {r : Reg} {thn els : Stmt ι w} {T : ℕ}
    {D M : ℤ}
    (ht : Triple S C (fun s => P s ∧ s.regs r ≠ 0) thn Q T D M)
    (he : Triple S C (fun s => P s ∧ s.regs r = 0) els Q T D M) :
    Triple S C P (.ifNZ r thn els) Q (C.branch + T) D M := by
  intro s hs
  by_cases hr : s.regs r = 0
  · obtain ⟨s', t, d, p, hexec, hq, hT, hD, hM⟩ := he s ⟨hs, hr⟩
    exact ⟨s', C.branch + t, d, p, .ifNZ_false hr hexec, hq,
      Nat.add_le_add_left hT _, hD, hM⟩
  · obtain ⟨s', t, d, p, hexec, hq, hT, hD, hM⟩ := ht s ⟨hs, hr⟩
    exact ⟨s', C.branch + t, d, p, .ifNZ_true hr hexec, hq,
      Nat.add_le_add_left hT _, hD, hM⟩

/-- The loop rule. `I k` is the invariant before the guard when at most `k`
iterations remain; `J k` is the invariant right after the guard.

* The guard takes `I k` to `J k` within `(Tg, Dg, Mg)`.
* If the guard's flag is up, at least one iteration remains (`hpos`), and the body
  takes `J (k+1)` back to `I k` within `(Tb, Db, Mb)`.

Time is linear in `k`. Both memory bounds are `base + k * max (Dg + Db) 0`, with
`max` against 0 because the loop may exit early and fewer iterations free less. So
when each iteration's net `Dg + Db` is `≤ 0`, memory being reused, neither net nor
peak grows with `k`. -/
theorem whileNZ_measure {I J : ℕ → State w → Prop} {g body : Stmt ι w} {r : Reg}
    {Tg Tb : ℕ} {Dg Mg Db Mb : ℤ}
    (hg : ∀ k, Triple S C (I k) g (J k) Tg Dg Mg)
    (hpos : ∀ k s, J k s → s.regs r ≠ 0 → ∃ k', k = k' + 1)
    (hb : ∀ k, Triple S C (fun s => J (k + 1) s ∧ s.regs r ≠ 0) body (I k) Tb Db Mb) :
    ∀ k, Triple S C (I k) (.whileNZ g r body)
      (fun s => ∃ k', J k' s ∧ s.regs r = 0)
      ((k + 1) * (Tg + C.branch) + k * Tb)
      (Dg + k * max (Dg + Db) 0)
      (max Mg (Dg + Mb) + k * max (Dg + Db) 0) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    obtain ⟨s₁, tg, dg, pg, heg, hj, htg, hdg, hpg⟩ := hg 0 s hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨s₁, tg + C.branch, dg, pg, .while_done heg hr, ⟨0, hj, hr⟩,
        ?_, ?_, ?_⟩
      · omega
      · push_cast; omega
      · push_cast; omega
    · obtain ⟨k', hk'⟩ := hpos 0 s₁ hj hr
      omega
  | succ k ih =>
    intro s hs
    have hnn : (0 : ℤ) ≤ (k : ℤ) * max (Dg + Db) 0 :=
      mul_nonneg (Int.natCast_nonneg k) (le_max_right _ _)
    have hsplit : ((k : ℤ) + 1) * max (Dg + Db) 0
        = max (Dg + Db) 0 + (k : ℤ) * max (Dg + Db) 0 := by ring
    obtain ⟨s₁, tg, dg, pg, heg, hj, htg, hdg, hpg⟩ := hg (k + 1) s hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨s₁, tg + C.branch, dg, pg, .while_done heg hr, ⟨k + 1, hj, hr⟩,
        ?_, ?_, ?_⟩
      · calc tg + C.branch ≤ Tg + C.branch := Nat.add_le_add_right htg _
          _ ≤ (k + 1 + 1) * (Tg + C.branch) + (k + 1) * Tb := by nlinarith
      · push_cast; omega
      · push_cast; omega
    · obtain ⟨s₂, tb, db, pb, heb, hi, htb, hdb, hpb⟩ := hb k s₁ ⟨hj, hr⟩
      obtain ⟨s₃, tl, dl, pl, hel, hq, htl, hdl, hpl⟩ := ih s₂ hi
      refine ⟨s₃, tg + C.branch + tb + tl, dg + db + dl,
        max pg (dg + max pb (db + pl)),
        Exec.while_step_nil heg hr heb hel, hq, ?_, ?_, ?_⟩
      · have : (k + 1 + 1) * (Tg + C.branch) + (k + 1) * Tb
            = (Tg + C.branch) + Tb + ((k + 1) * (Tg + C.branch) + k * Tb) := by ring
        omega
      · push_cast at hdl ⊢
        omega
      · push_cast at hpl ⊢
        omega

/-! ### Framing

Anything a statement provably doesn't write (a decidable, syntactic check) can be
carried across its triple for free. -/

/-- Carry a fact about an untouched register and an untouched buffer family across a
triple. Instantiate `R` with e.g. `fun s => s.regs 3 = x ∧ s.bufs 0 = arr`; the
`hR` hypothesis is discharged by `Exec.frame_reg`/`Exec.frame_buf` + `decide`. -/
theorem frame_post {P Q R : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M)
    (hR : ∀ s s' t d p, Exec S C c s [] s' t d p → R s → R s') :
    Triple S C (fun s => P s ∧ R s) c (fun s => Q s ∧ R s) T D M := by
  intro s ⟨hp, hr⟩
  obtain ⟨s', t, d, p, hexec, hq, hT, hD, hM⟩ := h s hp
  exact ⟨s', t, d, p, hexec, ⟨hq, hR s s' t d p hexec hr⟩, hT, hD, hM⟩

/-- Specialization: a register the statement never writes keeps its value. -/
theorem frame_reg {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ} {r : Reg}
    {v : Word w} (h : Triple S C P c Q T D M) (hw : ¬ c.Writes r) :
    Triple S C (fun s => P s ∧ s.regs r = v) c (fun s => Q s ∧ s.regs r = v) T D M :=
  h.frame_post fun _ _ _ _ _ hexec hr => (hexec.frame_reg hw).trans hr

/-- Specialization: a buffer the statement never touches keeps its contents. -/
theorem frame_buf {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ} {b : BufId}
    {arr : Array (Word w)} (h : Triple S C P c Q T D M) (ht : ¬ c.Touches b) :
    Triple S C (fun s => P s ∧ s.bufs b = arr) c (fun s => Q s ∧ s.bufs b = arr) T D M :=
  h.frame_post fun _ _ _ _ _ hexec hb => (hexec.frame_buf ht).trans hb

/-- A triple can be established by running: if, from every precondition state, some fuel
makes the interpreter return a result meeting the postcondition and the bounds against
the implementation that answers nothing, the triple holds. -/
theorem of_run {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : ∀ s, P s → ∃ f s' τ t d p,
      run S C (DImpl.abort : DImpl ι Unit w) f c s () = some (s', (), τ, t, d, p) ∧
        Q s' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M) :
    Triple S C P c Q T D M := by
  intro s hs
  obtain ⟨f, s', τ, t, d, p, hr, hq, ht, hd, hp⟩ := h s hs
  obtain ⟨he, hrep⟩ := run_sound f hr
  obtain rfl := (DImpl.replay_abort _ _ τ).mp hrep
  exact ⟨s', t, d, p, he, hq, ht, hd, hp⟩

end Triple

/-! ## Decoupled judgments: time-only and space-only triples

A `Triple` carries all three bounds at once, forcing every proof to do the memory
algebra even when only a running-time bound is wanted, and vice versa. `TimeTriple`
and `SpaceTriple` are the two halves. They keep the same total-correctness core, an
`Exec` derivation being exhibited, so termination and memory safety are still
proved, but bound one resource only and drop the other's arithmetic from the rules
entirely: `TimeTriple.seq` has no `max` profile algebra, `SpaceTriple.whileNZ_measure`
no trip-count time term.

The halves lose nothing. `Triple.time`/`Triple.space` project a full triple, and
because the machine is deterministic on query-free runs the executions exhibited by a
`TimeTriple` and a `SpaceTriple` from the same state are the *same* execution, so
`TimeTriple.and_space` recombines separately proved bounds after the fact.
Decoupling is not only convenience: a bound of one kind can exist while the other
provably does not, as with `Drain` in `Examples.lean`, a loop with a
trip-count-independent space bound but no uniform time bound. -/

/-- Time-only total-correctness triple: from any state satisfying `P`, the statement
terminates (memory-safely, calling no oracle) in a state satisfying `Q` within `t ≤ T`
time units. The execution's memory profile is existentially forgotten. -/
def TimeTriple (S : OSpec ι) (C : CostModel) (P : State w → Prop) (c : Stmt ι w)
    (Q : State w → Prop) (T : ℕ) : Prop :=
  ∀ s, P s → ∃ s' t d p, Exec S C c s [] s' t d p ∧ Q s' ∧ t ≤ T

/-- Space-only total-correctness triple: net live-memory change `d ≤ D` and peak
growth `p ≤ M`. The running time is existentially forgotten; the statement still
terminates, an `Exec` derivation being exhibited, but `t` is unbounded. -/
def SpaceTriple (S : OSpec ι) (C : CostModel) (P : State w → Prop) (c : Stmt ι w)
    (Q : State w → Prop) (D M : ℤ) : Prop :=
  ∀ s, P s → ∃ s' t d p, Exec S C c s [] s' t d p ∧ Q s' ∧ d ≤ D ∧ p ≤ M

/-- Forget the memory bounds of a full triple. -/
theorem Triple.time {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) : TimeTriple S C P c Q T := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, hT, _, _⟩ := h s hs
  exact ⟨s', t, d, p, hexec, hq, hT⟩

/-- Forget the time bound of a full triple. -/
theorem Triple.space {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) : SpaceTriple S C P c Q D M := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, _, hD, hM⟩ := h s hs
  exact ⟨s', t, d, p, hexec, hq, hD, hM⟩

namespace TimeTriple

/-- Recombination: the machine is deterministic on query-free runs, so the executions
exhibited by a time-only and a space-only triple from the same state coincide, and
separately proved bounds hold of the one real execution. -/
theorem and_space {P Q₁ Q₂ : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h₁ : TimeTriple S C P c Q₁ T) (h₂ : SpaceTriple S C P c Q₂ D M) :
    Triple S C P c (fun s => Q₁ s ∧ Q₂ s) T D M := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq₁, hT⟩ := h₁ s hs
  obtain ⟨s'', t', d', p', hexec', hq₂, hD, hM⟩ := h₂ s hs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec.deterministic hexec'
  exact ⟨s', t, d, p, hexec, ⟨hq₁, hq₂⟩, hT, hD, hM⟩

/-- Recombination when the two judgments share a postcondition. -/
theorem and_space' {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h₁ : TimeTriple S C P c Q T) (h₂ : SpaceTriple S C P c Q D M) :
    Triple S C P c Q T D M :=
  (h₁.and_space h₂).conseq (fun _ => id) (fun _ h => h.1) (le_refl _) (le_refl _)
    (le_refl _)

/-- Code containing no `memAlloc` gets a space triple for free from a time triple:
the execution the time triple already exhibits satisfies `d ≤ 0 ∧ p ≤ 0` outright
(`Exec.allocFree_space`). -/
theorem space_of_allocFree {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ}
    (h : TimeTriple S C P c Q T) (ha : c.AllocFree) : SpaceTriple S C P c Q 0 0 := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, _⟩ := h s hs
  obtain ⟨hd, hp⟩ := hexec.allocFree_space ha
  exact ⟨s', t, d, p, hexec, hq, hd, hp⟩

/-- The interface is irrelevant to a time triple. -/
theorem respec {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ}
    (h : TimeTriple S C P c Q T) (S' : OSpec ι) : TimeTriple S' C P c Q T := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, ht⟩ := h s hs
  exact ⟨s', t, d, p, hexec.respec rfl S', hq, ht⟩

theorem conseq {P P' Q Q' : State w → Prop} {c : Stmt ι w} {T T' : ℕ}
    (h : TimeTriple S C P c Q T) (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s)
    (hT : T ≤ T') : TimeTriple S C P' c Q' T' := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, ht⟩ := h s (hP s hs)
  exact ⟨s', t, d, p, hexec, hQ s' hq, ht.trans hT⟩

theorem weaken {P Q : State w → Prop} {c : Stmt ι w} {T T' : ℕ}
    (h : TimeTriple S C P c Q T) (hT : T ≤ T') : TimeTriple S C P c Q T' :=
  h.conseq (fun _ => id) (fun _ => id) hT

protected theorem skip {P Q : State w → Prop} (h : ∀ s, P s → Q s) :
    TimeTriple S C P (.skip : Stmt ι w) Q 0 :=
  (Triple.skip h).time

/-- Sequencing time bounds is plain addition; none of `Triple.seq`'s (net, peak)
profile algebra appears, which is the point of the decoupled judgment. -/
protected theorem seq {P R Q : State w → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℕ}
    (h₁ : TimeTriple S C P c₁ R T₁) (h₂ : TimeTriple S C R c₂ Q T₂) :
    TimeTriple S C P (c₁ ;; c₂) Q (T₁ + T₂) := by
  intro s hs
  obtain ⟨s₁, t₁, d₁, p₁, he₁, hr, ht₁⟩ := h₁ s hs
  obtain ⟨s₂, t₂, d₂, p₂, he₂, hq, ht₂⟩ := h₂ s₁ hr
  exact ⟨s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂), he₁.seq_nil he₂, hq,
    Nat.add_le_add ht₁ ht₂⟩

/-! ### Instruction rules

Projections of the corresponding `Triple` rules, except `memAlloc`, whose full rule
carries a memory obligation a time bound does not need. -/

protected theorem imm {P Q : State w → Prop} {d : Reg} {v : Word w}
    (h : ∀ s, P s → Q (s.setReg d v)) : TimeTriple S C P (.imm d v : Stmt ι w) Q C.imm :=
  (Triple.imm h).time

protected theorem mov {P Q : State w → Prop} {d a : Reg}
    (h : ∀ s, P s → Q (s.setReg d (s.regs a))) :
    TimeTriple S C P (.mov d a : Stmt ι w) Q C.mov :=
  (Triple.mov h).time

protected theorem un {P Q : State w → Prop} {op : UnOp} {d a : Reg}
    (h : ∀ s, P s → Q (s.setReg d (op.eval (s.regs a)))) :
    TimeTriple S C P (.un op d a : Stmt ι w) Q (C.un op) :=
  (Triple.un h).time

protected theorem bin {P Q : State w → Prop} {op : BinOp} {d a b : Reg}
    (h : ∀ s, P s → Q (s.setReg d (op.eval (s.regs a) (s.regs b)))) :
    TimeTriple S C P (.bin op d a b : Stmt ι w) Q (C.bin op) :=
  (Triple.bin h).time

/-- Reserve capacity (dynamic). Unlike the other time rules the capacity bound `N`
does not disappear: the charge `C.memAlloc + newCap * C.allocPerWord` is
data-dependent, so bounding the requested capacity is what a time bound needs. -/
protected theorem memAlloc {P Q : State w → Prop} {b : BufId} {n : Reg} {N : ℕ}
    (h : ∀ s, P s → (s.regs n).toNat ≤ N ∧ Q (s.allocBuf b (s.regs n).toNat)) :
    TimeTriple S C P (.memAlloc b n : Stmt ι w) Q (C.memAlloc + N * C.allocPerWord) :=
  (Triple.memAlloc h).time

/-- Reserve capacity (immediate): statically priced, no side obligation. -/
protected theorem memAllocI {P Q : State w → Prop} {b : BufId} {n : ℕ}
    (h : ∀ s, P s → Q (s.allocBuf b n)) :
    TimeTriple S C P (.memAllocI b n : Stmt ι w) Q (C.memAlloc + n * C.allocPerWord) :=
  (Triple.memAllocI h).time

protected theorem memFree {P Q : State w → Prop} {b : BufId}
    (h : ∀ s, P s → Q (s.allocBuf b 0)) :
    TimeTriple S C P (.memFree b : Stmt ι w) Q C.memFree :=
  (Triple.memFree h).time

protected theorem memLen {P Q : State w → Prop} {d : Reg} {b : BufId}
    (h : ∀ s, P s → Q (s.setReg d (BitVec.ofNat w (s.bufs b).size))) :
    TimeTriple S C P (.memLen d b : Stmt ι w) Q C.memLen :=
  (Triple.memLen h).time

protected theorem memLoad {P Q : State w → Prop} {d : Reg} {b : BufId} {i : Reg}
    (h : ∀ s, P s → ∃ hlt : (s.regs i).toNat < (s.bufs b).size,
      Q (s.setReg d (s.bufs b)[(s.regs i).toNat])) :
    TimeTriple S C P (.memLoad d b i : Stmt ι w) Q C.memLoad :=
  (Triple.memLoad h).time

protected theorem memStore {P Q : State w → Prop} {b : BufId} {i src : Reg}
    (h : ∀ s, P s → ∃ hlt : (s.regs i).toNat < (s.bufs b).size,
      Q (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) hlt))) :
    TimeTriple S C P (.memStore b i src : Stmt ι w) Q C.memStore :=
  (Triple.memStore h).time

protected theorem memPush {P Q : State w → Prop} {b : BufId} {src : Reg}
    (h : ∀ s, P s → (s.bufs b).size < s.caps b
      ∧ Q (s.setBuf b ((s.bufs b).push (s.regs src)))) :
    TimeTriple S C P (.memPush b src : Stmt ι w) Q C.memPush :=
  (Triple.memPush h).time

protected theorem memPop {P Q : State w → Prop} {b : BufId}
    (h : ∀ s, P s → Q (s.setBuf b (s.bufs b).pop)) :
    TimeTriple S C P (.memPop b : Stmt ι w) Q C.memPop :=
  (Triple.memPop h).time

protected theorem ifNZ {P Q : State w → Prop} {r : Reg} {thn els : Stmt ι w} {T : ℕ}
    (ht : TimeTriple S C (fun s => P s ∧ s.regs r ≠ 0) thn Q T)
    (he : TimeTriple S C (fun s => P s ∧ s.regs r = 0) els Q T) :
    TimeTriple S C P (.ifNZ r thn els) Q (C.branch + T) := by
  intro s hs
  by_cases hr : s.regs r = 0
  · obtain ⟨s', t, d, p, hexec, hq, hT⟩ := he s ⟨hs, hr⟩
    exact ⟨s', C.branch + t, d, p, .ifNZ_false hr hexec, hq, Nat.add_le_add_left hT _⟩
  · obtain ⟨s', t, d, p, hexec, hq, hT⟩ := ht s ⟨hs, hr⟩
    exact ⟨s', C.branch + t, d, p, .ifNZ_true hr hexec, hq, Nat.add_le_add_left hT _⟩

/-- The time-only loop rule: the measure-indexed structure of
`Triple.whileNZ_measure`, the measure being what proves termination, with no memory
hypotheses and no memory conclusion. Time is linear in `k`. -/
theorem whileNZ_measure {I J : ℕ → State w → Prop} {g body : Stmt ι w} {r : Reg}
    {Tg Tb : ℕ}
    (hg : ∀ k, TimeTriple S C (I k) g (J k) Tg)
    (hpos : ∀ k s, J k s → s.regs r ≠ 0 → ∃ k', k = k' + 1)
    (hb : ∀ k, TimeTriple S C (fun s => J (k + 1) s ∧ s.regs r ≠ 0) body (I k) Tb) :
    ∀ k, TimeTriple S C (I k) (.whileNZ g r body)
      (fun s => ∃ k', J k' s ∧ s.regs r = 0)
      ((k + 1) * (Tg + C.branch) + k * Tb) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    obtain ⟨s₁, tg, dg, pg, heg, hj, htg⟩ := hg 0 s hs
    by_cases hr : s₁.regs r = 0
    · exact ⟨s₁, tg + C.branch, dg, pg, .while_done heg hr, ⟨0, hj, hr⟩, by omega⟩
    · obtain ⟨k', hk'⟩ := hpos 0 s₁ hj hr
      omega
  | succ k ih =>
    intro s hs
    obtain ⟨s₁, tg, dg, pg, heg, hj, htg⟩ := hg (k + 1) s hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨s₁, tg + C.branch, dg, pg, .while_done heg hr, ⟨k + 1, hj, hr⟩, ?_⟩
      calc tg + C.branch ≤ Tg + C.branch := Nat.add_le_add_right htg _
        _ ≤ (k + 1 + 1) * (Tg + C.branch) + (k + 1) * Tb := by nlinarith
    · obtain ⟨s₂, tb, db, pb, heb, hi, htb⟩ := hb k s₁ ⟨hj, hr⟩
      obtain ⟨s₃, tl, dl, pl, hel, hq, htl⟩ := ih s₂ hi
      refine ⟨s₃, tg + C.branch + tb + tl, dg + db + dl,
        max pg (dg + max pb (db + pl)), Exec.while_step_nil heg hr heb hel, hq, ?_⟩
      have : (k + 1 + 1) * (Tg + C.branch) + (k + 1) * Tb
          = (Tg + C.branch) + Tb + ((k + 1) * (Tg + C.branch) + k * Tb) := by ring
      omega

/-! ### Framing -/

theorem frame_post {P Q R : State w → Prop} {c : Stmt ι w} {T : ℕ}
    (h : TimeTriple S C P c Q T)
    (hR : ∀ s s' t d p, Exec S C c s [] s' t d p → R s → R s') :
    TimeTriple S C (fun s => P s ∧ R s) c (fun s => Q s ∧ R s) T := by
  intro s ⟨hp, hr⟩
  obtain ⟨s', t, d, p, hexec, hq, hT⟩ := h s hp
  exact ⟨s', t, d, p, hexec, ⟨hq, hR s s' t d p hexec hr⟩, hT⟩

/-- A register the statement never writes keeps its value. -/
theorem frame_reg {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {r : Reg}
    {v : Word w} (h : TimeTriple S C P c Q T) (hw : ¬ c.Writes r) :
    TimeTriple S C (fun s => P s ∧ s.regs r = v) c (fun s => Q s ∧ s.regs r = v) T :=
  h.frame_post fun _ _ _ _ _ hexec hr => (hexec.frame_reg hw).trans hr

/-- A buffer the statement never touches keeps its contents. -/
theorem frame_buf {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {b : BufId}
    {arr : Array (Word w)} (h : TimeTriple S C P c Q T) (ht : ¬ c.Touches b) :
    TimeTriple S C (fun s => P s ∧ s.bufs b = arr) c (fun s => Q s ∧ s.bufs b = arr) T :=
  h.frame_post fun _ _ _ _ _ hexec hb => (hexec.frame_buf ht).trans hb

end TimeTriple

namespace SpaceTriple

/-- The interface is irrelevant to a space triple. -/
theorem respec {P Q : State w → Prop} {c : Stmt ι w} {D M : ℤ}
    (h : SpaceTriple S C P c Q D M) (S' : OSpec ι) : SpaceTriple S' C P c Q D M := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, hd, hp⟩ := h s hs
  exact ⟨s', t, d, p, hexec.respec rfl S', hq, hd, hp⟩

theorem conseq {P P' Q Q' : State w → Prop} {c : Stmt ι w} {D D' M M' : ℤ}
    (h : SpaceTriple S C P c Q D M) (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s)
    (hD : D ≤ D') (hM : M ≤ M') : SpaceTriple S C P' c Q' D' M' := by
  intro s hs
  obtain ⟨s', t, d, p, hexec, hq, hd, hp⟩ := h s (hP s hs)
  exact ⟨s', t, d, p, hexec, hQ s' hq, hd.trans hD, hp.trans hM⟩

theorem weaken {P Q : State w → Prop} {c : Stmt ι w} {D D' M M' : ℤ}
    (h : SpaceTriple S C P c Q D M) (hD : D ≤ D') (hM : M ≤ M') :
    SpaceTriple S C P c Q D' M' :=
  h.conseq (fun _ => id) (fun _ => id) hD hM

protected theorem skip {P Q : State w → Prop} (h : ∀ s, P s → Q s) :
    SpaceTriple S C P (.skip : Stmt ι w) Q 0 0 :=
  (Triple.skip h).space

/-- Sequencing composes the memory profile exactly as in `Triple.seq`, with no time
arithmetic anywhere. -/
protected theorem seq {P R Q : State w → Prop} {c₁ c₂ : Stmt ι w} {D₁ M₁ D₂ M₂ : ℤ}
    (h₁ : SpaceTriple S C P c₁ R D₁ M₁) (h₂ : SpaceTriple S C R c₂ Q D₂ M₂) :
    SpaceTriple S C P (c₁ ;; c₂) Q (D₁ + D₂) (max M₁ (D₁ + M₂)) := by
  intro s hs
  obtain ⟨s₁, t₁, d₁, p₁, he₁, hr, hd₁, hp₁⟩ := h₁ s hs
  obtain ⟨s₂, t₂, d₂, p₂, he₂, hq, hd₂, hp₂⟩ := h₂ s₁ hr
  exact ⟨s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂), he₁.seq_nil he₂, hq,
    by omega, by omega⟩

/-! ### Instruction rules

All projections of the corresponding `Triple` rules; the dropped time bound never
constrains anything. -/

protected theorem imm {P Q : State w → Prop} {d : Reg} {v : Word w}
    (h : ∀ s, P s → Q (s.setReg d v)) : SpaceTriple S C P (.imm d v : Stmt ι w) Q 0 0 :=
  (Triple.imm h).space

protected theorem mov {P Q : State w → Prop} {d a : Reg}
    (h : ∀ s, P s → Q (s.setReg d (s.regs a))) :
    SpaceTriple S C P (.mov d a : Stmt ι w) Q 0 0 :=
  (Triple.mov h).space

protected theorem un {P Q : State w → Prop} {op : UnOp} {d a : Reg}
    (h : ∀ s, P s → Q (s.setReg d (op.eval (s.regs a)))) :
    SpaceTriple S C P (.un op d a : Stmt ι w) Q 0 0 :=
  (Triple.un h).space

protected theorem bin {P Q : State w → Prop} {op : BinOp} {d a b : Reg}
    (h : ∀ s, P s → Q (s.setReg d (op.eval (s.regs a) (s.regs b)))) :
    SpaceTriple S C P (.bin op d a b : Stmt ι w) Q 0 0 :=
  (Triple.bin h).space

/-- Reserve capacity (dynamic), charging at most `N`. With no time bound to draw,
this rule is proved directly rather than projected, keeping the finer *charge* bound
`newCap - oldCap ≤ N`, which may use knowledge of the old capacity and may even be
negative, instead of `Triple.memAlloc`'s bound on the requested capacity. -/
protected theorem memAlloc {P Q : State w → Prop} {b : BufId} {n : Reg} {N : ℤ}
    (h : ∀ s, P s → (((s.regs n).toNat : ℤ) - (s.caps b : ℤ) ≤ N)
      ∧ Q (s.allocBuf b (s.regs n).toNat)) :
    SpaceTriple S C P (.memAlloc b n : Stmt ι w) Q N (max N 0) := by
  intro s hs
  obtain ⟨hN, hq⟩ := h s hs
  exact ⟨_, _, _, _, .memAlloc, hq, hN, by omega⟩

/-- Reserve capacity (immediate), charging at most the syntactic capacity `n`. -/
protected theorem memAllocI {P Q : State w → Prop} {b : BufId} {n : ℕ}
    (h : ∀ s, P s → Q (s.allocBuf b n)) :
    SpaceTriple S C P (.memAllocI b n : Stmt ι w) Q n n :=
  (Triple.memAllocI h).space

protected theorem memFree {P Q : State w → Prop} {b : BufId}
    (h : ∀ s, P s → Q (s.allocBuf b 0)) : SpaceTriple S C P (.memFree b : Stmt ι w) Q 0 0 :=
  (Triple.memFree h).space

/-- Free with a known lower bound `K` on the released capacity: credits `-K`. -/
protected theorem memFree' {P Q : State w → Prop} {b : BufId} {K : ℕ}
    (h : ∀ s, P s → K ≤ s.caps b ∧ Q (s.allocBuf b 0)) :
    SpaceTriple S C P (.memFree b : Stmt ι w) Q (-(K : ℤ)) 0 :=
  (Triple.memFree' h).space

protected theorem memLen {P Q : State w → Prop} {d : Reg} {b : BufId}
    (h : ∀ s, P s → Q (s.setReg d (BitVec.ofNat w (s.bufs b).size))) :
    SpaceTriple S C P (.memLen d b : Stmt ι w) Q 0 0 :=
  (Triple.memLen h).space

protected theorem memLoad {P Q : State w → Prop} {d : Reg} {b : BufId} {i : Reg}
    (h : ∀ s, P s → ∃ hlt : (s.regs i).toNat < (s.bufs b).size,
      Q (s.setReg d (s.bufs b)[(s.regs i).toNat])) :
    SpaceTriple S C P (.memLoad d b i : Stmt ι w) Q 0 0 :=
  (Triple.memLoad h).space

protected theorem memStore {P Q : State w → Prop} {b : BufId} {i src : Reg}
    (h : ∀ s, P s → ∃ hlt : (s.regs i).toNat < (s.bufs b).size,
      Q (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) hlt))) :
    SpaceTriple S C P (.memStore b i src : Stmt ι w) Q 0 0 :=
  (Triple.memStore h).space

protected theorem memPush {P Q : State w → Prop} {b : BufId} {src : Reg}
    (h : ∀ s, P s → (s.bufs b).size < s.caps b
      ∧ Q (s.setBuf b ((s.bufs b).push (s.regs src)))) :
    SpaceTriple S C P (.memPush b src : Stmt ι w) Q 0 0 :=
  (Triple.memPush h).space

protected theorem memPop {P Q : State w → Prop} {b : BufId}
    (h : ∀ s, P s → Q (s.setBuf b (s.bufs b).pop)) :
    SpaceTriple S C P (.memPop b : Stmt ι w) Q 0 0 :=
  (Triple.memPop h).space

protected theorem ifNZ {P Q : State w → Prop} {r : Reg} {thn els : Stmt ι w} {D M : ℤ}
    (ht : SpaceTriple S C (fun s => P s ∧ s.regs r ≠ 0) thn Q D M)
    (he : SpaceTriple S C (fun s => P s ∧ s.regs r = 0) els Q D M) :
    SpaceTriple S C P (.ifNZ r thn els) Q D M := by
  intro s hs
  by_cases hr : s.regs r = 0
  · obtain ⟨s', t, d, p, hexec, hq, hD, hM⟩ := he s ⟨hs, hr⟩
    exact ⟨s', C.branch + t, d, p, .ifNZ_false hr hexec, hq, hD, hM⟩
  · obtain ⟨s', t, d, p, hexec, hq, hD, hM⟩ := ht s ⟨hs, hr⟩
    exact ⟨s', C.branch + t, d, p, .ifNZ_true hr hexec, hq, hD, hM⟩

/-- The space-only loop rule: same measure-indexed structure as
`Triple.whileNZ_measure`, same memory bounds `base + k * max (Dg + Db) 0`, so a
memory-reusing iteration (`Dg + Db ≤ 0`) gives trip-count-independent bounds. No
time bound in the conclusion, hence no `Tg`/`Tb` hypotheses. -/
theorem whileNZ_measure {I J : ℕ → State w → Prop} {g body : Stmt ι w} {r : Reg}
    {Dg Mg Db Mb : ℤ}
    (hg : ∀ k, SpaceTriple S C (I k) g (J k) Dg Mg)
    (hpos : ∀ k s, J k s → s.regs r ≠ 0 → ∃ k', k = k' + 1)
    (hb : ∀ k, SpaceTriple S C (fun s => J (k + 1) s ∧ s.regs r ≠ 0) body (I k) Db Mb) :
    ∀ k, SpaceTriple S C (I k) (.whileNZ g r body)
      (fun s => ∃ k', J k' s ∧ s.regs r = 0)
      (Dg + k * max (Dg + Db) 0)
      (max Mg (Dg + Mb) + k * max (Dg + Db) 0) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    obtain ⟨s₁, tg, dg, pg, heg, hj, hdg, hpg⟩ := hg 0 s hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨s₁, tg + C.branch, dg, pg, .while_done heg hr, ⟨0, hj, hr⟩, ?_, ?_⟩
      · push_cast; omega
      · push_cast; omega
    · obtain ⟨k', hk'⟩ := hpos 0 s₁ hj hr
      omega
  | succ k ih =>
    intro s hs
    have hnn : (0 : ℤ) ≤ (k : ℤ) * max (Dg + Db) 0 :=
      mul_nonneg (Int.natCast_nonneg k) (le_max_right _ _)
    have hsplit : ((k : ℤ) + 1) * max (Dg + Db) 0
        = max (Dg + Db) 0 + (k : ℤ) * max (Dg + Db) 0 := by ring
    obtain ⟨s₁, tg, dg, pg, heg, hj, hdg, hpg⟩ := hg (k + 1) s hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨s₁, tg + C.branch, dg, pg, .while_done heg hr, ⟨k + 1, hj, hr⟩, ?_, ?_⟩
      · push_cast; omega
      · push_cast; omega
    · obtain ⟨s₂, tb, db, pb, heb, hi, hdb, hpb⟩ := hb k s₁ ⟨hj, hr⟩
      obtain ⟨s₃, tl, dl, pl, hel, hq, hdl, hpl⟩ := ih s₂ hi
      refine ⟨s₃, tg + C.branch + tb + tl, dg + db + dl,
        max pg (dg + max pb (db + pl)), Exec.while_step_nil heg hr heb hel, hq, ?_, ?_⟩
      · push_cast at hdl ⊢
        omega
      · push_cast at hpl ⊢
        omega

/-! ### Framing -/

theorem frame_post {P Q R : State w → Prop} {c : Stmt ι w} {D M : ℤ}
    (h : SpaceTriple S C P c Q D M)
    (hR : ∀ s s' t d p, Exec S C c s [] s' t d p → R s → R s') :
    SpaceTriple S C (fun s => P s ∧ R s) c (fun s => Q s ∧ R s) D M := by
  intro s ⟨hp, hr⟩
  obtain ⟨s', t, d, p, hexec, hq, hD, hM⟩ := h s hp
  exact ⟨s', t, d, p, hexec, ⟨hq, hR s s' t d p hexec hr⟩, hD, hM⟩

/-- A register the statement never writes keeps its value. -/
theorem frame_reg {P Q : State w → Prop} {c : Stmt ι w} {D M : ℤ} {r : Reg}
    {v : Word w} (h : SpaceTriple S C P c Q D M) (hw : ¬ c.Writes r) :
    SpaceTriple S C (fun s => P s ∧ s.regs r = v) c (fun s => Q s ∧ s.regs r = v) D M :=
  h.frame_post fun _ _ _ _ _ hexec hr => (hexec.frame_reg hw).trans hr

/-- A buffer the statement never touches keeps its contents. -/
theorem frame_buf {P Q : State w → Prop} {c : Stmt ι w} {D M : ℤ} {b : BufId}
    {arr : Array (Word w)} (h : SpaceTriple S C P c Q D M) (ht : ¬ c.Touches b) :
    SpaceTriple S C (fun s => P s ∧ s.bufs b = arr) c (fun s => Q s ∧ s.bufs b = arr)
      D M :=
  h.frame_post fun _ _ _ _ _ hexec hb => (hexec.frame_buf ht).trans hb

end SpaceTriple

/-! ## Triples against a deterministic implementation -/

/-- Total correctness against the deterministic stateful implementation `H`: from any
machine state and hidden state satisfying `P`, the statement terminates memory-safely
with a transcript that `H` produces (replaying it from the hidden state succeeds), in a
machine and hidden state satisfying `Q`, within the bounds. Assertions may read the
hidden state (a tape cursor, a hash table, an adversary's coins). The fixed-tape triple
of the old machine is `TripleD tapeSpec C (tapeD tape)`, the cursor being the hidden
state. -/
def TripleD (S : OSpec ι) (C : CostModel) (H : DImpl ι σ w) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s st, P s st → ∃ τ s' st' t d p, Exec S C c s τ s' t d p ∧
    H.replay st τ = some st' ∧ Q s' st' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M

namespace TripleD

variable {H : DImpl ι σ w}

theorem conseq {P P' Q Q' : State w → σ → Prop} {c : Stmt ι w} {T T' : ℕ} {D D' M M' : ℤ}
    (h : TripleD S C H P c Q T D M) (hP : ∀ s st, P' s st → P s st)
    (hQ : ∀ s st, Q s st → Q' s st) (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') :
    TripleD S C H P' c Q' T' D' M' := by
  intro s st hs
  obtain ⟨τ, s', st', t, d, p, he, hr, hq, ht, hd, hp⟩ := h s st (hP s st hs)
  exact ⟨τ, s', st', t, d, p, he, hr, hQ s' st' hq, ht.trans hT, hd.trans hD, hp.trans hM⟩

theorem weaken {P Q : State w → σ → Prop} {c : Stmt ι w} {T T' : ℕ} {D D' M M' : ℤ}
    (h : TripleD S C H P c Q T D M) (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') :
    TripleD S C H P c Q T' D' M' :=
  h.conseq (fun _ _ => id) (fun _ _ => id) hT hD hM

/-- A query-free triple holds against every deterministic implementation, with the
hidden state untouched and any hidden-state invariant `R` carried across. -/
theorem of_triple {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) (R : σ → Prop) :
    TripleD S C H (fun s st => P s ∧ R st) c (fun s st => Q s ∧ R st) T D M := by
  rintro s st ⟨hp, hr⟩
  obtain ⟨s', t, d, p, he, hq, ht, hd, hm⟩ := h s hp
  exact ⟨[], s', st, t, d, p, he, rfl, ⟨hq, hr⟩, ht, hd, hm⟩

/-- `of_triple` with the hidden state pinned: the run leaves it where it was. -/
theorem of_triple' {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) (st₀ : σ) :
    TripleD S C H (fun s st => P s ∧ st = st₀) c (fun s st => Q s ∧ st = st₀) T D M :=
  of_triple h (· = st₀)

protected theorem skip {P Q : State w → σ → Prop} (h : ∀ s st, P s st → Q s st) :
    TripleD S C H P (.skip : Stmt ι w) Q 0 0 0 :=
  fun s st hs => ⟨[], s, st, 0, 0, 0, .skip, rfl, h s st hs, le_rfl, le_rfl, le_rfl⟩

/-- Sequential composition: the replayed transcripts concatenate (`DImpl.replay_append`). -/
protected theorem seq {P R Q : State w → σ → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℕ}
    {D₁ M₁ D₂ M₂ : ℤ} (h₁ : TripleD S C H P c₁ R T₁ D₁ M₁)
    (h₂ : TripleD S C H R c₂ Q T₂ D₂ M₂) :
    TripleD S C H P (c₁ ;; c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂)) := by
  intro s st hs
  obtain ⟨τ₁, s₁, st₁, t₁, d₁, p₁, he₁, hr₁, hr, ht₁, hd₁, hp₁⟩ := h₁ s st hs
  obtain ⟨τ₂, s₂, st₂, t₂, d₂, p₂, he₂, hr₂, hq, ht₂, hd₂, hp₂⟩ := h₂ s₁ st₁ hr
  refine ⟨τ₁ ++ τ₂, s₂, st₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂), Exec.seq he₁ he₂, ?_, hq,
    by omega, by omega, by omega⟩
  rw [DImpl.replay_append, hr₁, Option.bind_some, hr₂]

/-- **One call.** The call site must match the interface (`ha`, `hd`, `hn`); from every
precondition state the implementation must answer (no abort) with a well-shaped answer,
and the postcondition must hold of the state with the answer written into `dsts` and the
implementation's next hidden state. Time `1`, memory-neutral. -/
protected theorem query {P Q : State w → σ → Prop} {o : ι} {dsts args : List Reg}
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (h : ∀ s st, P s st → ∃ a st', H o (args.map s.regs) st = some (a, st') ∧
      a.length = S.cod o ∧ Q (s.setRegs dsts a) st') :
    TripleD S C H P (.query o dsts args) Q 1 0 0 := by
  intro s st hs
  obtain ⟨a, st', hH, hl, hq⟩ := h s st hs
  exact ⟨[⟨o, args.map s.regs, a⟩], _, st', 1, 0, 0, .query ha hd hn hl,
    (DImpl.replay_singleton H st st' _).mpr hH, hq, le_rfl, le_rfl, le_rfl⟩

/-- Lift a deterministic rule into `TripleD`: an instruction rule of `Triple` holds
against every implementation, reading the hidden state in its assertions. -/
theorem of_triple_pointwise {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : ∀ st, Triple S C (fun s => P s st) c (fun s => Q s st) T D M) :
    TripleD S C H P c Q T D M := by
  intro s st hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hm⟩ := h st s hs
  exact ⟨[], s', st, t, d, p, he, rfl, hq, ht, hd, hm⟩

protected theorem ifNZ {P Q : State w → σ → Prop} {r : Reg} {thn els : Stmt ι w} {T : ℕ}
    {D M : ℤ}
    (ht : TripleD S C H (fun s st => P s st ∧ s.regs r ≠ 0) thn Q T D M)
    (he : TripleD S C H (fun s st => P s st ∧ s.regs r = 0) els Q T D M) :
    TripleD S C H P (.ifNZ r thn els) Q (C.branch + T) D M := by
  intro s st hs
  by_cases hr : s.regs r = 0
  · obtain ⟨τ, s', st', t, d, p, hexec, hrep, hq, hT, hD, hM⟩ := he s st ⟨hs, hr⟩
    exact ⟨τ, s', st', C.branch + t, d, p, .ifNZ_false hr hexec, hrep, hq,
      Nat.add_le_add_left hT _, hD, hM⟩
  · obtain ⟨τ, s', st', t, d, p, hexec, hrep, hq, hT, hD, hM⟩ := ht s st ⟨hs, hr⟩
    exact ⟨τ, s', st', C.branch + t, d, p, .ifNZ_true hr hexec, hrep, hq,
      Nat.add_le_add_left hT _, hD, hM⟩

/-- The loop rule against a deterministic implementation: `Triple.whileNZ_measure`, with
invariants that may read the hidden state. -/
theorem whileNZ_measure {I J : ℕ → State w → σ → Prop} {g body : Stmt ι w} {r : Reg}
    {Tg Tb : ℕ} {Dg Mg Db Mb : ℤ}
    (hg : ∀ k, TripleD S C H (I k) g (J k) Tg Dg Mg)
    (hpos : ∀ k s st, J k s st → s.regs r ≠ 0 → ∃ k', k = k' + 1)
    (hb : ∀ k, TripleD S C H (fun s st => J (k + 1) s st ∧ s.regs r ≠ 0) body (I k)
      Tb Db Mb) :
    ∀ k, TripleD S C H (I k) (.whileNZ g r body)
      (fun s st => ∃ k', J k' s st ∧ s.regs r = 0)
      ((k + 1) * (Tg + C.branch) + k * Tb)
      (Dg + k * max (Dg + Db) 0)
      (max Mg (Dg + Mb) + k * max (Dg + Db) 0) := by
  intro k
  induction k with
  | zero =>
    intro s st hs
    obtain ⟨τg, s₁, st₁, tg, dg, pg, heg, hrg, hj, htg, hdg, hpg⟩ := hg 0 s st hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨τg, s₁, st₁, tg + C.branch, dg, pg, .while_done heg hr, hrg, ⟨0, hj, hr⟩,
        ?_, ?_, ?_⟩
      · omega
      · push_cast; omega
      · push_cast; omega
    · obtain ⟨k', hk'⟩ := hpos 0 s₁ st₁ hj hr
      omega
  | succ k ih =>
    intro s st hs
    have hnn : (0 : ℤ) ≤ (k : ℤ) * max (Dg + Db) 0 :=
      mul_nonneg (Int.natCast_nonneg k) (le_max_right _ _)
    have hsplit : ((k : ℤ) + 1) * max (Dg + Db) 0
        = max (Dg + Db) 0 + (k : ℤ) * max (Dg + Db) 0 := by ring
    obtain ⟨τg, s₁, st₁, tg, dg, pg, heg, hrg, hj, htg, hdg, hpg⟩ := hg (k + 1) s st hs
    by_cases hr : s₁.regs r = 0
    · refine ⟨τg, s₁, st₁, tg + C.branch, dg, pg, .while_done heg hr, hrg,
        ⟨k + 1, hj, hr⟩, ?_, ?_, ?_⟩
      · calc tg + C.branch ≤ Tg + C.branch := Nat.add_le_add_right htg _
          _ ≤ (k + 1 + 1) * (Tg + C.branch) + (k + 1) * Tb := by nlinarith
      · push_cast; omega
      · push_cast; omega
    · obtain ⟨τb, s₂, st₂, tb, db, pb, heb, hrb, hi, htb, hdb, hpb⟩ := hb k s₁ st₁ ⟨hj, hr⟩
      obtain ⟨τl, s₃, st₃, tl, dl, pl, hel, hrl, hq, htl, hdl, hpl⟩ := ih s₂ st₂ hi
      refine ⟨τg ++ τb ++ τl, s₃, st₃, tg + C.branch + tb + tl, dg + db + dl,
        max pg (dg + max pb (db + pl)), .while_step heg hr heb hel, ?_, hq, ?_, ?_, ?_⟩
      · rw [DImpl.replay_append, DImpl.replay_append, hrg, Option.bind_some, hrb,
          Option.bind_some, hrl]
      · have : (k + 1 + 1) * (Tg + C.branch) + (k + 1) * Tb
            = (Tg + C.branch) + Tb + ((k + 1) * (Tg + C.branch) + k * Tb) := by ring
        omega
      · push_cast at hdl ⊢
        omega
      · push_cast at hpl ⊢
        omega

/-- Frame rule: a machine-state property preserved by every run of `c` survives `c`. -/
theorem frame_post {P Q : State w → σ → Prop} {R : State w → Prop} {c : Stmt ι w} {T : ℕ}
    {D M : ℤ} (h : TripleD S C H P c Q T D M)
    (hR : ∀ s τ s' t d p, Exec S C c s τ s' t d p → R s → R s') :
    TripleD S C H (fun s st => P s st ∧ R s) c (fun s st => Q s st ∧ R s) T D M := by
  rintro s st ⟨hp, hr⟩
  obtain ⟨τ, s', st', t, d, p, he, hrep, hq, ht, hd, hm⟩ := h s st hp
  exact ⟨τ, s', st', t, d, p, he, hrep, ⟨hq, hR _ _ _ _ _ _ he hr⟩, ht, hd, hm⟩

/-- A register the statement never writes keeps its value, whatever the oracle answers. -/
theorem frame_reg {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ} {r : Reg}
    {v : Word w} (h : TripleD S C H P c Q T D M) (hw : ¬ c.Writes r) :
    TripleD S C H (fun s st => P s st ∧ s.regs r = v) c (fun s st => Q s st ∧ s.regs r = v)
      T D M :=
  h.frame_post (R := fun s => s.regs r = v) fun _ _ _ _ _ _ he hr => (he.frame_reg hw).trans hr

/-- A buffer the statement never touches keeps its contents, whatever the oracle
answers. -/
theorem frame_buf {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ} {b : BufId}
    {arr : Array (Word w)} (h : TripleD S C H P c Q T D M) (ht : ¬ c.Touches b) :
    TripleD S C H (fun s st => P s st ∧ s.bufs b = arr) c
      (fun s st => Q s st ∧ s.bufs b = arr) T D M :=
  h.frame_post (R := fun s => s.bufs b = arr) fun _ _ _ _ _ _ he hb =>
    (he.frame_buf ht).trans hb

/-- Reuse a triple proved against a restricted interface and implementation after renaming
the ports into a bigger world. -/
theorem mapO {S' : OSpec κ} {H' : DImpl κ σ w} {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℕ} {D M : ℤ} (e : ι → κ)
    (h : TripleD (S'.comap e) C (H'.comap e) P c Q T D M) :
    TripleD S' C H' P (c.mapO e) Q T D M := by
  intro s st hs
  obtain ⟨τ, s', st', t, d, p, he, hrep, hq, ht, hd, hm⟩ := h s st hs
  exact ⟨τ.map (Query.map e), s', st', t, d, p, he.mapO e,
    (DImpl.replay_comap H' e st τ) ▸ hrep, hq, ht, hd, hm⟩

/-- A `TripleD` can be established by running: if, from every precondition state, some
fuel makes the interpreter return a result meeting the postcondition and the bounds, the
triple holds. -/
theorem of_run {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : ∀ s st, P s st → ∃ f s' st' τ t d p,
      run S C H f c s st = some (s', st', τ, t, d, p) ∧ Q s' st' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M) :
    TripleD S C H P c Q T D M := by
  intro s st hs
  obtain ⟨f, s', st', τ, t, d, p, hr, hq, ht, hd, hp⟩ := h s st hs
  obtain ⟨he, hrep⟩ := run_sound f hr
  exact ⟨τ, s', st', t, d, p, he, hrep, hq, ht, hd, hp⟩

/-- Conversely, a `TripleD` is witnessed by the interpreter: with enough fuel it returns
the certified run. -/
theorem run {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : TripleD S C H P c Q T D M) {s : State w} {st : σ} (hs : P s st) :
    ∃ f s' st' τ t d p, Caliper.run S C H f c s st = some (s', st', τ, t, d, p) ∧
      Q s' st' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M := by
  obtain ⟨τ, s', st', t, d, p, he, hrep, hq, ht, hd, hp⟩ := h s st hs
  obtain ⟨f, hf⟩ := run_complete he hrep
  exact ⟨f, s', st', τ, t, d, p, hf, hq, ht, hd, hp⟩

/-- One draw from a fixed tape: the word under the cursor lands in `d` and the cursor
advances. -/
protected theorem rand {tape : RandomTape w} {P Q : State w → ℕ → Prop} {d : Reg}
    (h : ∀ s pos, P s pos → Q (s.setReg d (tape pos)) (pos + 1)) :
    TripleD tapeSpec C (tapeD tape) P (Stmt.rand d) Q 1 0 0 :=
  TripleD.query rfl rfl (List.nodup_singleton d) fun s pos hs =>
    ⟨[tape pos], pos + 1, rfl, rfl, h s pos hs⟩

end TripleD

end Caliper
