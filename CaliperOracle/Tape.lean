import CaliperOracle.Interp
import Caliper.Triple
import Caliper.Retry

/-!
# The tape as an oracle instance; fixed-tape adequacy

The old random tape is one implementation of the tape interface `tapeSpec` (`rand : 0 → 1`),
and old Caliper is connected to the oracle machine only through the adequacy theorems here
(design of record `docs/design/oracles.md` §8, step 7 of §14).

* **Three implementations of one port.** `uniformImpl` (hidden state `Unit`) is the
  stateless uniform sampler: independence of successive draws is a property of the
  implementation, so the cursor disappears. `uniformCursor` (hidden state `ℕ`) is the same
  sampler counting its calls, the exact target of probabilistic adequacy. `tapeD tape` is a
  fixed tape as an executable deterministic implementation, whose hidden state is the old
  `State.tapePos`.
* **Weights.** `trace_uniform`: a transcript of `k` well-shaped draws weighs `(2^w)⁻¹ ^ k`.
  `trace_uniformCursor`: the counting sampler weighs the same and its cursor advances by
  exactly the number of draws; `wpT_uniformCursor` and `ProbTriple.uniformCursor_iff` move
  every expectation and every cursor-blind spec between the two (a data refinement, proved
  here at the trace level since the generic `abstract` rule lives in the lifting layer).
* **Translation.** `ofOld` maps old statements to tape-world statements
  (`rand d ↦ query .rand [d] []`), `State.ofOld`/`State.toOld` forget and restore the cursor.
* **Fixed-tape adequacy, both directions** (`fixedTape_adequacy`): an old execution on
  `tape` is exactly a new execution whose transcript `tapeD tape` replays from the old cursor
  to the new one. So `Caliper.Triple C tape` is `TripleD … (tapeD tape)`
  (`Triple.of_legacy_tape`, `Triple.to_legacy_tape`).
* **Legacy deterministic code in any world.** `Stmt.legacy` retypes a `RandomFree` old
  program into any port type `κ`, and `Triple.of_legacy` carries its old triple to a
  deterministic triple against any interface and any price table with the same base costs.
* **Interpreter adequacy.** `run_adequacy`: fuel for fuel, the oracle interpreter against
  `tapeD tape` on `ofOld c` computes the old `Caliper.run` (transcript dropped, cursor put
  back), so old interpreter evaluations survive verbatim.
* **Replay.** Caliper's `retryZero` on a fixed tape with the numbers of `Examples/Retry.lean`:
  the derivation (`retryZero_replay`), the old run recovered by backward adequacy
  (`retryZero_replay_old`), and the new interpreter's run checked by `decide`.
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel RandomTape)

variable {ι κ : Type} {w : ℕ}

/-! ## The tape implementations -/

/-- The uniform law on `w`-bit words, as a PMF (`Caliper.uniformWord`). -/
noncomputable def uniformPMF (w : ℕ) : PMF (Word w) := (Caliper.uniformWord w).toPMF

theorem uniformPMF_apply (v : Word w) : uniformPMF w v = ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformPMF, MeasureTheory.Measure.toPMF_apply, Caliper.uniformWord_singleton]

/-- **The uniform tape as a stateless sampler.** Every draw is a fresh uniform word; the
cursor is gone, because independence of successive answers is a property of the
implementation, not of a position in a tape. -/
noncomputable def uniformImpl : Impl TapeOp Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

/-- **The uniform sampler with a cursor.** The same law, counting its calls in the hidden
state: the exact counterpart of the old `uniformTape` with `State.tapePos`. -/
noncomputable def uniformCursor : Impl TapeOp ℕ w :=
  fun _ _ n => (uniformPMF w).map fun v => some ([v], n + 1)

/-- **A fixed tape** as an executable deterministic implementation: the hidden state is the
old cursor `State.tapePos`. -/
def tapeD (tape : RandomTape w) : DImpl TapeOp ℕ w := fun _ _ pos => some ([tape pos], pos + 1)

@[simp] theorem tapeD_apply (tape : RandomTape w) (o : TapeOp) (x : List (Word w)) (pos : ℕ) :
    tapeD tape o x pos = some ([tape pos], pos + 1) := rfl

open Classical in
/-- One uniform draw, pushed into a one-word answer with a fixed next hidden state. -/
theorem uniformPMF_map_apply {β : Type} (z z' : β) (a : List (Word w)) :
    (uniformPMF w).map (fun v => (some ([v], z) : Option (List (Word w) × β))) (some (a, z')) =
      if a.length = 1 ∧ z' = z then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  by_cases h : a.length = 1 ∧ z' = z
  · obtain ⟨ha, rfl⟩ := h
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp ha
    have hinj : Function.Injective
        (fun v : Word w => (some ([v], z') : Option (List (Word w) × β))) := by
      intro v₁ v₂ hv
      simpa using hv
    rw [pmf_map_apply_of_injective _ hinj v, uniformPMF_apply]
    simp
  · rw [pmf_map_apply_of_not_mem_range]
    · simp only [h, ↓reduceIte]
    · intro v hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      exact h ⟨by rw [← hv.1]; rfl, hv.2.symm⟩

theorem uniformImpl_apply (o : TapeOp) (x : List (Word w)) (a : List (Word w)) :
    uniformImpl o x () (some (a, ())) = if a.length = 1 then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformImpl, uniformPMF_map_apply]
  simp

open Classical in
theorem uniformCursor_apply (o : TapeOp) (x : List (Word w)) (n n' : ℕ) (a : List (Word w)) :
    uniformCursor o x n (some (a, n')) =
      if a.length = 1 ∧ n' = n + 1 then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformCursor, uniformPMF_map_apply]
  congr 1

/-- A uniform draw always answers exactly one word. -/
private theorem uniformPMF_map_lossless {β : Type} (z : β) :
    ∑' a, ∑' st', (uniformPMF w).map (fun v => (some ([v], z) : Option (List (Word w) × β)))
      (some (a, st')) * ind (a.length = 1) = 1 := by
  classical
  calc ∑' a, ∑' st', (uniformPMF w).map (fun v => (some ([v], z) : Option (List (Word w) × β)))
        (some (a, st')) * ind (a.length = 1)
      = ∑' a, ∑' st', (uniformPMF w).map (fun v => (some ([v], z) : Option (List (Word w) × β)))
        (some (a, st')) := by
        congr 1; funext a; congr 1; funext st'
        rw [uniformPMF_map_apply]
        by_cases h : a.length = 1 ∧ st' = z
        · simp [h.1, h.2]
        · simp [h]
    _ = ∑' p : Option (List (Word w) × β),
          (uniformPMF w).map (fun v => (some ([v], z) : Option (List (Word w) × β))) p := by
        rw [← tsum_prod (f := fun a st' => (uniformPMF w).map
          (fun v => (some ([v], z) : Option (List (Word w) × β))) (some (a, st')))]
        have h0 : (uniformPMF w).map (fun v => (some ([v], z) : Option (List (Word w) × β)))
            none = 0 := pmf_map_apply_of_not_mem_range _ (fun _ h => by cases h)
        refine (Option.some_injective _).tsum_eq (f := (uniformPMF w).map
          (fun v => (some ([v], z) : Option (List (Word w) × β)))) ?_
        intro x hx
        cases x with
        | none => exact absurd h0 hx
        | some y => exact ⟨y, rfl⟩
    _ = 1 := PMF.tsum_coe _

theorem uniformImpl_lossless : (uniformImpl (w := w)).Lossless tapeSpec :=
  fun _ _ _ _ => uniformPMF_map_lossless ()

theorem uniformCursor_lossless : (uniformCursor (w := w)).Lossless tapeSpec :=
  fun _ _ n _ => uniformPMF_map_lossless (n + 1)

theorem tapeD_lossless (tape : RandomTape w) : (tapeD tape).toImpl.Lossless tapeSpec :=
  DImpl.toImpl_lossless fun _ _ _ _ => ⟨_, _, rfl, rfl⟩

/-! ## Weights of the tape implementations -/

open Classical in
/-- **The weight of a transcript under the uniform sampler**: `2^{-w}` per draw, provided
every recorded answer is one word. -/
theorem trace_uniform (τ : Transcript TapeOp w) :
    trace uniformImpl () τ () =
      if ∀ q ∈ τ, q.ans.length = 1 then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ ^ τ.length else 0 := by
  induction τ with
  | nil => simp
  | cons q τ ih =>
    rw [trace_cons, tsum_eq_single ()]
    · rw [uniformImpl_apply, ih]
      simp only [List.mem_cons, forall_eq_or_imp, List.length_cons, pow_succ]
      by_cases h1 : q.ans.length = 1 <;> by_cases h2 : ∀ a ∈ τ, a.ans.length = 1 <;>
        simp [h1, h2, mul_comm]
    · intro u hu; exact absurd rfl hu

open Classical in
/-- **The counting sampler weighs what the stateless one does**, and its cursor advances by
exactly the number of draws. -/
theorem trace_uniformCursor (n n' : ℕ) (τ : Transcript TapeOp w) :
    trace uniformCursor n τ n' = if n' = n + τ.length then trace uniformImpl () τ () else 0 := by
  induction τ generalizing n with
  | nil =>
    simp only [trace_nil, List.length_nil, Nat.add_zero]
    by_cases h : n' = n <;> simp [h]
  | cons q τ ih =>
    rw [trace_cons, trace_cons, tsum_eq_single (n + 1), tsum_eq_single ()]
    · rw [uniformCursor_apply, uniformImpl_apply, ih]
      simp only [List.length_cons, and_true]
      rw [show n + 1 + τ.length = n + (τ.length + 1) by omega]
      by_cases h1 : q.ans.length = 1 <;> by_cases h2 : n' = n + (τ.length + 1) <;>
        simp [h1, h2]
    · intro u hu; exact absurd rfl hu
    · intro m hm
      rw [uniformCursor_apply]
      simp [hm]

/-- **Data refinement, cursor vs no cursor, at the level of expectations.** Every
expectation under the counting sampler is the expectation under the stateless sampler of
the same observable read at cursor `n + |τ|`. -/
theorem wpT_uniformCursor (S : OSpec TapeOp) (C : OCost TapeOp) (c : Stmt TapeOp w)
    (s : State w) (n : ℕ) (f : Transcript TapeOp w → Outcome w → ℕ → ℝ≥0∞) :
    wpT S uniformCursor C c s n f =
      wpT S uniformImpl C c s () (fun τ r _ => f τ r (n + τ.length)) := by
  classical
  unfold wpT
  congr 1; funext τ
  rw [tsum_eq_single (n + τ.length), tsum_eq_single ()]
  · rw [trace_uniformCursor]; simp
  · intro u hu; exact absurd rfl hu
  · intro m hm; rw [trace_uniformCursor]; simp [hm]

/-- Cursor-blind expectations agree under the two samplers. -/
theorem wp_uniformCursor (S : OSpec TapeOp) (C : OCost TapeOp) (c : Stmt TapeOp w)
    (s : State w) (n : ℕ) (f : Outcome w → ℝ≥0∞) :
    wp S uniformCursor C c s n (fun r _ => f r) = wp S uniformImpl C c s () (fun r _ => f r) :=
  wpT_uniformCursor S C c s n _

/-- **Cursor vs no cursor, at the level of specifications** (`uniformCursor_abstract` of the
design): a spec proved against the stateless sampler holds against the counting one, from
every cursor. -/
theorem ProbTriple.uniformCursor_abstract {S : OSpec TapeOp} {C : OCost TapeOp}
    {P Q : State w → Unit → Prop} {c : Stmt TapeOp w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S uniformImpl C P c Q T D M) :
    ProbTriple S uniformCursor C (fun s _ => P s ()) c (fun s _ => Q s ()) T D M := by
  intro s n hs
  obtain ⟨h1, h2⟩ := h s () hs
  refine ⟨?_, ?_⟩
  · rw [wp, wpT_uniformCursor]; exact h1
  · rw [wp, wpT_uniformCursor]; exact h2

/-- The two samplers satisfy the same cursor-blind specifications. -/
theorem ProbTriple.uniformCursor_iff {S : OSpec TapeOp} {C : OCost TapeOp}
    {P Q : State w → Prop} {c : Stmt TapeOp w} {T : ℝ≥0∞} {D M : ℤ} :
    ProbTriple S uniformCursor C (fun s _ => P s) c (fun s _ => Q s) T D M ↔
      ProbTriple S uniformImpl C (fun s _ => P s) c (fun s _ => Q s) T D M := by
  constructor
  · intro h s u hs
    obtain ⟨h1, h2⟩ := h s 0 hs
    rw [wp, wpT_uniformCursor] at h1 h2
    exact ⟨h1, h2⟩
  · exact ProbTriple.uniformCursor_abstract

/-! ## Translating old programs and states -/

/-- Old programs in the tape world: `rand d ↦ query .rand [d] []`, everything else
verbatim. -/
def ofOld : Caliper.Stmt w → Stmt TapeOp w
  | .skip => .skip
  | .seq a b => .seq (ofOld a) (ofOld b)
  | .imm d v => .imm d v
  | .rand d => .query .rand [d] []
  | .mov d a => .mov d a
  | .un op d a => .un op d a
  | .bin op d a b => .bin op d a b
  | .memAlloc b n => .memAlloc b n
  | .memAllocI b n => .memAllocI b n
  | .memFree b => .memFree b
  | .memLen d b => .memLen d b
  | .memLoad d b i => .memLoad d b i
  | .memStore b i src => .memStore b i src
  | .memPush b src => .memPush b src
  | .memPop b => .memPop b
  | .ifNZ c a b => .ifNZ c (ofOld a) (ofOld b)
  | .whileNZ g c b => .whileNZ (ofOld g) c (ofOld b)

/-- Forget the tape cursor: it becomes hidden state of a tape implementation. -/
def State.ofOld (s : Caliper.State w) : State w := ⟨s.regs, s.bufs, s.caps⟩

/-- Restore an old state from a machine state and a cursor. -/
def State.toOld (s : State w) (pos : ℕ) : Caliper.State w :=
  { tapePos := pos, regs := s.regs, bufs := s.bufs, caps := s.caps }

@[simp] theorem State.ofOld_toOld (s : State w) (pos : ℕ) : State.ofOld (s.toOld pos) = s := rfl

@[simp] theorem State.toOld_ofOld (s : Caliper.State w) : (State.ofOld s).toOld s.tapePos = s :=
  rfl

@[simp] theorem State.tapePos_toOld (s : State w) (pos : ℕ) : (s.toOld pos).tapePos = pos := rfl

theorem State.toOld_ofOld_of {s : Caliper.State w} {pos : ℕ} (h : s.tapePos = pos) :
    (State.ofOld s).toOld pos = s := by
  subst h; rfl

/-- The translation of an old program is query-free exactly when it was random-free. -/
@[simp] theorem ofOld_queryFree_iff (c : Caliper.Stmt w) : (ofOld c).QueryFree ↔ c.RandomFree := by
  induction c <;> simp_all [ofOld, Stmt.UsesOnly, Caliper.Stmt.RandomFree]

/-- Every call site of a translated program is a well-shaped tape draw. -/
theorem ofOld_wellArity (c : Caliper.Stmt w) : (ofOld c).WellArity tapeSpec := by
  induction c <;> simp_all [ofOld, Stmt.WellArity]

/-! ## Fixed-tape adequacy -/

/-- Splitting a replay of a concatenation. -/
theorem DImpl.replay_append_eq_some {σ : Type} (H : DImpl ι σ w) {st st₂ : σ}
    {τ₁ τ₂ : Transcript ι w} :
    H.replay st (τ₁ ++ τ₂) = some st₂ ↔ ∃ st₁, H.replay st τ₁ = some st₁ ∧ H.replay st₁ τ₂ = some st₂ := by
  rw [DImpl.replay_append, Option.bind_eq_some_iff]

/-- **Forward adequacy.** An old execution on `tape` is a new execution of the translated
program whose transcript the fixed tape replays from the old cursor to the new one. -/
theorem exec_ofOld {C : CostModel} {tape : RandomTape w} {c : Caliper.Stmt w}
    {s s' : Caliper.State w} {t : ℕ} {d p : ℤ} (h : Caliper.Exec C tape c s s' t d p) :
    ∃ τ, Exec tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ (State.ofOld s') t d p ∧
      (tapeD tape).replay s.tapePos τ = some s'.tapePos := by
  induction h with
  | skip => exact ⟨[], .skip, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨τ₁, h₁, r₁⟩ := ih₁
    obtain ⟨τ₂, h₂, r₂⟩ := ih₂
    exact ⟨τ₁ ++ τ₂, .seq h₁ h₂, DImpl.replay_append_eq_some _ |>.mpr ⟨_, r₁, r₂⟩⟩
  | imm => exact ⟨[], .imm, rfl⟩
  | @rand d s =>
    refine ⟨[⟨.rand, [], [tape s.tapePos]⟩], ?_, ?_⟩
    · exact Exec.query (S := tapeSpec) (C := OCost.ofCost C) (o := .rand) (dsts := [d])
        (args := []) (s := State.ofOld s) (ans := [tape s.tapePos]) rfl rfl
        (List.nodup_singleton d) rfl
    · simp [DImpl.replay_cons]
  | mov => exact ⟨[], .mov, rfl⟩
  | un => exact ⟨[], .un, rfl⟩
  | bin => exact ⟨[], .bin, rfl⟩
  | memAlloc => exact ⟨[], .memAlloc, rfl⟩
  | memAllocI => exact ⟨[], .memAllocI, rfl⟩
  | memFree => exact ⟨[], .memFree, rfl⟩
  | memLen => exact ⟨[], .memLen, rfl⟩
  | memLoad h => exact ⟨[], .memLoad h, rfl⟩
  | memStore h => exact ⟨[], .memStore h, rfl⟩
  | memPush h => exact ⟨[], .memPush h, rfl⟩
  | memPop => exact ⟨[], .memPop, rfl⟩
  | ifNZ_true hc _ ih =>
    obtain ⟨τ, h, r⟩ := ih
    exact ⟨τ, .ifNZ_true hc h, r⟩
  | ifNZ_false hc _ ih =>
    obtain ⟨τ, h, r⟩ := ih
    exact ⟨τ, .ifNZ_false hc h, r⟩
  | while_done _ hz ih =>
    obtain ⟨τ, h, r⟩ := ih
    exact ⟨τ, .while_done h hz, r⟩
  | while_step _ hn _ _ ihg ihb ihl =>
    obtain ⟨τg, hg, rg⟩ := ihg
    obtain ⟨τb, hb, rb⟩ := ihb
    obtain ⟨τl, hl, rl⟩ := ihl
    refine ⟨τg ++ τb ++ τl, .while_step hg hn hb hl, ?_⟩
    exact DImpl.replay_append_eq_some _ |>.mpr
      ⟨_, DImpl.replay_append_eq_some _ |>.mpr ⟨_, rg, rb⟩, rl⟩

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **Backward adequacy.** A new execution of a translated program, whose transcript the
fixed tape replays from `pos` to `pos'`, is an old execution on that tape from cursor `pos`
to cursor `pos'`. -/
theorem Exec.toOld {C : CostModel} {tape : RandomTape w} {c' : Stmt TapeOp w}
    {ns ns' : State w} {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ}
    (h : Exec tapeSpec (OCost.ofCost C) c' ns τ ns' t d p) :
    ∀ (c : Caliper.Stmt w), ofOld c = c' → ∀ pos pos' : ℕ,
      (tapeD tape).replay pos τ = some pos' →
      Caliper.Exec C tape c (ns.toOld pos) (ns'.toOld pos') t d p := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.seq.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨p₁, r₁, r₂⟩ := (DImpl.replay_append_eq_some _).mp hr
    exact .seq (ih₁ _ rfl _ _ r₁) (ih₂ _ rfl _ _ r₂)
  | @query o dsts args s ans ha hd hn hans =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.query.injEq] at hc
    obtain ⟨-, rfl, rfl⟩ := hc
    cases o
    simp only [DImpl.replay_cons, tapeD_apply, List.map_nil] at hr
    split at hr
    · rename_i hans'
      simp only [DImpl.replay_nil, Option.some.injEq] at hr
      subst hr hans'
      exact .rand
    · cases hr
  | ifNZ_true hz _ ih =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.ifNZ.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact .ifNZ_true hz (ih _ rfl _ _ hr)
  | ifNZ_false hz _ ih =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.ifNZ.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact .ifNZ_false hz (ih _ rfl _ _ hr)
  | while_done _ hz ih =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.whileNZ.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact .while_done (ih _ rfl _ _ hr) hz
  | while_step _ hnz _ _ ihg ihb ihl =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.whileNZ.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    obtain ⟨p₂, r₁₂, rl⟩ := (DImpl.replay_append_eq_some _).mp hr
    obtain ⟨p₁, rg, rb⟩ := (DImpl.replay_append_eq_some _).mp r₁₂
    exact .while_step (ihg _ rfl _ _ rg) hnz (ihb _ rfl _ _ rb) (ihl _ rfl _ _ rl)
  | skip =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq] at hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .skip
  | imm =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.imm.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .imm
  | mov =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.mov.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .mov
  | un =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.un.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .un
  | bin =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.bin.injEq] at hc
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .bin
  | memAlloc =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memAlloc.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memAlloc
  | memAllocI =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memAllocI.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memAllocI
  | memFree =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memFree.injEq] at hc
    subst hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memFree
  | memLen =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memLen.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memLen
  | memLoad hb =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memLoad.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memLoad hb
  | memStore hb =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memStore.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memStore hb
  | memPush hb =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memPush.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memPush hb
  | memPop =>
    intro c hc pos pos' hr
    cases c <;> simp only [ofOld, reduceCtorEq, Stmt.memPop.injEq] at hc
    subst hc
    simp only [DImpl.replay_nil, Option.some.injEq] at hr; subst hr
    exact .memPop

/-- **Fixed-tape adequacy (both directions).** Old executions on `tape` are exactly the new
executions of the translated program whose transcript has weight one under the fixed tape
`tapeD tape`, started at the old cursor and ending at the new one. -/
theorem fixedTape_adequacy (C : CostModel) (tape : RandomTape w) (c : Caliper.Stmt w)
    (s s' : Caliper.State w) (t : ℕ) (d p : ℤ) :
    Caliper.Exec C tape c s s' t d p ↔
      ∃ τ, Exec tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ (State.ofOld s') t d p ∧
        trace (tapeD tape).toImpl s.tapePos τ s'.tapePos = 1 := by
  constructor
  · intro h
    obtain ⟨τ, he, hr⟩ := exec_ofOld h
    exact ⟨τ, he, (trace_toImpl_eq_one_iff _ _ _ _).mpr hr⟩
  · rintro ⟨τ, he, ht⟩
    exact he.toOld c rfl _ _ ((trace_toImpl_eq_one_iff _ _ _ _).mp ht)

/-- Fixed-tape adequacy from an arbitrary machine state and cursor. -/
theorem fixedTape_adequacy' (C : CostModel) (tape : RandomTape w) (c : Caliper.Stmt w)
    (s : State w) (pos : ℕ) (s' : Caliper.State w) (t : ℕ) (d p : ℤ) :
    Caliper.Exec C tape c (s.toOld pos) s' t d p ↔
      ∃ τ, Exec tapeSpec (OCost.ofCost C) (ofOld c) s τ (State.ofOld s') t d p ∧
        trace (tapeD tape).toImpl pos τ s'.tapePos = 1 :=
  fixedTape_adequacy C tape c (s.toOld pos) s' t d p

/-! ## Old fixed-tape triples are deterministic-implementation triples -/

/-- **Old fixed-tape triples are `TripleD`s against the tape implementation**, with the
cursor as hidden state visible to the assertions. -/
theorem Triple.of_legacy_tape {C : CostModel} {tape : RandomTape w}
    {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w} {T : ℕ} {D M : ℤ}
    (h : Caliper.Triple C tape P c Q T D M) :
    TripleD tapeSpec (OCost.ofCost C) (tapeD tape) (fun s n => P (s.toOld n)) (ofOld c)
      (fun s n => Q (s.toOld n)) T D M := by
  intro s n hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hp⟩ := h _ hs
  obtain ⟨τ, he', hr⟩ := exec_ofOld he
  exact ⟨τ, State.ofOld s', s'.tapePos, t, d, p, he', (trace_toImpl_eq_one_iff _ _ _ _).mpr hr,
    hq, ht, hd, hp⟩

/-- The converse: a `TripleD` against the tape implementation of a translated program is an
old fixed-tape triple. -/
theorem Triple.to_legacy_tape {C : CostModel} {tape : RandomTape w}
    {P Q : State w → ℕ → Prop} {c : Caliper.Stmt w} {T : ℕ} {D M : ℤ}
    (h : TripleD tapeSpec (OCost.ofCost C) (tapeD tape) P (ofOld c) Q T D M) :
    Caliper.Triple C tape (fun s => P (State.ofOld s) s.tapePos) c
      (fun s => Q (State.ofOld s) s.tapePos) T D M := by
  intro s hs
  obtain ⟨τ, s', st', t, d, p, he, htr, hq, ht, hd, hp⟩ := h _ _ hs
  exact ⟨s'.toOld st', t, d, p,
    he.toOld c rfl _ _ ((trace_toImpl_eq_one_iff _ _ _ _).mp htr), hq, ht, hd, hp⟩

/-- An old fixed-tape triple is a probabilistic triple against the fixed tape's Dirac
implementation. -/
theorem ProbTriple.of_legacy_tape {C : CostModel} {tape : RandomTape w}
    {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w} {T : ℕ} {D M : ℤ}
    (h : Caliper.Triple C tape P c Q T D M) :
    ProbTriple tapeSpec (tapeD tape).toImpl (OCost.ofCost C) (fun s n => P (s.toOld n))
      (ofOld c) (fun s n => Q (s.toOld n)) T D M :=
  ProbTriple.of_tripleD (Triple.of_legacy_tape h)

/-! ## Legacy deterministic code in any oracle world -/

/-- A query-free run transfers to any interface and any price table with the same base
costs, with the program retyped through the empty interface into any port type. -/
theorem Exec.transfer_queryFree {S : OSpec ι} {C : OCost ι} {S' : OSpec κ} {C' : OCost κ}
    (hC : C.toCostModel = C'.toCostModel) (e : Empty → κ) {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) :
    ∀ hc : c.QueryFree, Exec S' C' ((c.toEmpty hc).mapO e) s [] s' t d p := by
  obtain ⟨base, q⟩ := C
  obtain ⟨base', q'⟩ := C'
  simp only at hC
  subst hC
  induction h with
  | query => intro hc; exact hc.elim
  | seq _ _ ih₁ ih₂ => intro hc; exact .seq (ih₁ hc.1) (ih₂ hc.2)
  | ifNZ_true hz _ ih => intro hc; exact .ifNZ_true hz (ih hc.1)
  | ifNZ_false hz _ ih => intro hc; exact .ifNZ_false hz (ih hc.2)
  | while_done _ hz ih => intro hc; exact .while_done (ih hc.1) hz
  | while_step _ hn _ _ ihg ihb ihl =>
    intro hc; exact .while_step (ihg hc.1) hn (ihb hc.2) (ihl hc)
  | skip => intro _; exact .skip
  | imm => intro _; exact .imm
  | mov => intro _; exact .mov
  | un => intro _; exact .un
  | bin => intro _; exact .bin
  | memAlloc => intro _; exact .memAlloc
  | memAllocI => intro _; exact .memAllocI
  | memFree => intro _; exact .memFree
  | memLen => intro _; exact .memLen
  | memLoad hb => intro _; exact .memLoad hb
  | memStore hb => intro _; exact .memStore hb
  | memPush hb => intro _; exact .memPush hb
  | memPop => intro _; exact .memPop

/-- **Legacy deterministic code, usable in any oracle world.** A `RandomFree` old program,
retyped through the empty interface into the port type `κ`. -/
def Stmt.legacy (c : Caliper.Stmt w) (hc : c.RandomFree) : Stmt κ w :=
  ((ofOld c).toEmpty ((ofOld_queryFree_iff c).mpr hc)).mapO Empty.elim

/-- Legacy code makes no calls. -/
theorem Stmt.legacy_queryFree (c : Caliper.Stmt w) (hc : c.RandomFree) :
    (Stmt.legacy (κ := κ) c hc).QueryFree := by
  rw [Stmt.legacy, Stmt.QueryFree, Stmt.usesOnly_mapO]
  exact Stmt.queryFree_of_empty _

/-- **Old triples of random-free code are deterministic triples in every oracle world**, at
any cursor: against any interface `S` and any price table whose base costs are the old
ones. -/
theorem Triple.of_legacy_at {C : CostModel} {tape : RandomTape w}
    {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w} {T : ℕ} {D M : ℤ}
    (h : Caliper.Triple C tape P c Q T D M) (hc : c.RandomFree) (S : OSpec κ) (C' : OCost κ)
    (hC : C'.toCostModel = C) (pos : ℕ) :
    Triple S C' (fun s => P (s.toOld pos)) (Stmt.legacy c hc) (fun s => Q (s.toOld pos)) T D M := by
  intro s hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hp⟩ := h _ hs
  obtain ⟨τ, he', -⟩ := exec_ofOld he
  have hτ : τ = [] := he'.transcript_nil_of_queryFree ((ofOld_queryFree_iff c).mpr hc)
  subst hτ
  have hpos : s'.tapePos = pos := he.tapePos_eq_of_randomFree hc
  refine ⟨State.ofOld s', t, d, p, ?_, ?_, ht, hd, hp⟩
  · exact Exec.transfer_queryFree (C := OCost.ofCost C) hC.symm Empty.elim he' _
  · show Q ((State.ofOld s').toOld pos)
    rw [State.toOld_ofOld_of hpos]; exact hq

/-- **`Triple.of_legacy`** (design statement): old triples of random-free code, read at cursor
`0`, are deterministic triples against any interface and price table with the old base
costs. -/
theorem Triple.of_legacy {C : CostModel} {tape : RandomTape w}
    {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w} {T : ℕ} {D M : ℤ}
    (h : Caliper.Triple C tape P c Q T D M) (hc : c.RandomFree) (S : OSpec κ) (C' : OCost κ)
    (hC : C'.toCostModel = C) :
    Triple S C' (fun s => P (s.toOld 0)) (Stmt.legacy c hc) (fun s => Q (s.toOld 0)) T D M :=
  Triple.of_legacy_at h hc S C' hC 0

/-! ## Replay: `retryZero` on a fixed tape -/

/-- A one-bit tape whose first word is `1` and every later word `0`: `retryZero` fails once,
then succeeds. -/
def oneThenZero : RandomTape 1 := fun i => if i = 0 then 1 else 0

/-- The old fixed-tape execution of `retryZero 0` on `oneThenZero` from `State.init 1`:
two draws, time `2 * (1 + 1) = 4` under the unit table, as in `Examples/Retry.lean`. -/
theorem retryZero_old_exec :
    Caliper.Exec CostModel.unit oneThenZero (Caliper.retryZero 0) (Caliper.State.init 1)
      { (Caliper.State.init 1).setReg 0 0 with tapePos := 2 } 4 0 0 := by
  have h := Caliper.retryZero_exec CostModel.unit 0 (Caliper.State.init 1) oneThenZero 1
    ⟨fun i hi => by
      have : i = 0 := by omega
      subst this; decide, by decide⟩
  exact h

/-- **The replay**, in the oracle machine: the recorded transcript is two draws answering
`1` then `0`, the fixed tape replays it from cursor `0` to cursor `2`, and the price is `4`
under the unit table, as in the old example. -/
theorem retryZero_replay :
    Exec tapeSpec (OCost.ofCost CostModel.unit) (ofOld (Caliper.retryZero 0)) (State.init 1)
      [⟨.rand, [], [1]⟩, ⟨.rand, [], [0]⟩] ((State.init 1).setReg 0 0) 4 0 0 ∧
    trace (tapeD oneThenZero).toImpl 0 [⟨.rand, [], [1]⟩, ⟨.rand, [], [0]⟩] 2 = 1 := by
  refine ⟨?_, (trace_toImpl_eq_one_iff _ _ _ _).mpr (by decide)⟩
  have h₁ : Exec tapeSpec (OCost.ofCost CostModel.unit) (Stmt.query .rand [0] [] : Stmt TapeOp 1)
      (State.init 1) [⟨.rand, [], [1]⟩] ((State.init 1).setReg 0 1) 1 0 0 :=
    Exec.query rfl rfl (List.nodup_singleton 0) rfl
  have h₂ : Exec tapeSpec (OCost.ofCost CostModel.unit) (Stmt.query .rand [0] [] : Stmt TapeOp 1)
      ((State.init 1).setReg 0 1) [⟨.rand, [], [0]⟩] (((State.init 1).setReg 0 1).setReg 0 0)
      1 0 0 :=
    Exec.query rfl rfl (List.nodup_singleton 0) rfl
  have hdone := Exec.while_done (c := 0) (b := .skip) h₂ (by decide)
  have hstep := Exec.while_step h₁ (by decide) Exec.skip hdone
  have hs : ((State.init 1).setReg 0 1).setReg 0 0 = (State.init 1).setReg 0 0 := by
    simp only [State.setReg]
    congr 1; funext r; split <;> rfl
  rw [hs] at hstep
  exact hstep

/-- **The replay agrees with the old semantics**: by backward adequacy, the oracle-machine run
is an old fixed-tape run of `retryZero 0` on `oneThenZero`, and it is the one
`Caliper.retryZero_exec` describes (`retryZero_old_exec`). -/
theorem retryZero_replay_old :
    Caliper.Exec CostModel.unit oneThenZero (Caliper.retryZero 0) (Caliper.State.init 1)
      { (Caliper.State.init 1).setReg 0 0 with tapePos := 2 } 4 0 0 :=
  (fixedTape_adequacy CostModel.unit oneThenZero (Caliper.retryZero 0) (Caliper.State.init 1)
    { (Caliper.State.init 1).setReg 0 0 with tapePos := 2 } 4 0 0).mpr
    ⟨_, retryZero_replay.1, retryZero_replay.2⟩

/-- The replay as a probabilistic triple against the fixed tape: certain termination in the
zero word, with expected (here: exact) time `4`. -/
theorem retryZero_replay_spec :
    ProbTriple tapeSpec (tapeD oneThenZero).toImpl (OCost.ofCost CostModel.unit)
      (fun s n => s = State.init 1 ∧ n = 0) (ofOld (Caliper.retryZero 0))
      (fun s n => s.regs 0 = 0 ∧ n = 2) 4 0 0 := by
  apply ProbTriple.of_tripleD
  rintro s n ⟨rfl, rfl⟩
  obtain ⟨he, ht⟩ := retryZero_replay
  exact ⟨_, _, _, _, _, _, he, ht, ⟨by simp, rfl⟩, le_rfl, le_rfl, le_rfl⟩

/-! ## Interpreter adequacy -/

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **Interpreter adequacy, fuel for fuel.** The oracle interpreter against the fixed tape,
run on a translated program, computes exactly what the old interpreter computes, once the
transcript is dropped and the final cursor is put back into the state. So every old
`Caliper.run` evaluation survives verbatim. -/
theorem run_adequacy (C : CostModel) (tape : RandomTape w) :
    ∀ (f : ℕ) (c : Caliper.Stmt w) (s : State w) (pos : ℕ),
      (run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld c) s pos).map
        (fun r => (r.1.toOld r.2.1, r.2.2.2)) = Caliper.run C tape f c (s.toOld pos) := by
  intro f
  induction f with
  | zero => intro c s pos; rfl
  | succ f ih =>
    intro c s pos
    cases c with
    | seq c₁ c₂ =>
      simp only [ofOld, run, Caliper.run, Option.bind_eq_bind]
      rw [← ih c₁ s pos]
      rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld c₁) s pos with
        _ | ⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        rw [← ih c₂ s₁ st₁]
        rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld c₂) s₁ st₁ with
          _ | ⟨s₂, st₂, τ₂, t₂, d₂, p₂⟩
        · rfl
        · rfl
    | ifNZ r a b =>
      simp only [ofOld, run, Caliper.run, Option.bind_eq_bind]
      by_cases hz : s.regs r = 0
      · have hz' : (s.toOld pos).regs r = 0 := hz
        simp only [hz, hz', ↓reduceIte]
        rw [← ih b s pos]
        rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld b) s pos with
          _ | ⟨s', st', τ, t, d, p⟩ <;> rfl
      · have hz' : ¬ (s.toOld pos).regs r = 0 := hz
        simp only [hz, hz', ↓reduceIte]
        rw [← ih a s pos]
        rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld a) s pos with
          _ | ⟨s', st', τ, t, d, p⟩ <;> rfl
    | whileNZ g r b =>
      simp only [ofOld, run, Caliper.run, Option.bind_eq_bind]
      rw [← ih g s pos]
      rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld g) s pos with
        _ | ⟨s₁, st₁, τg, tg, dg, pg⟩
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        by_cases hz : s₁.regs r = 0
        · have hz' : (s₁.toOld st₁).regs r = 0 := hz
          simp only [hz, hz', ↓reduceIte, Option.map_some]
          rfl
        · have hz' : ¬ (s₁.toOld st₁).regs r = 0 := hz
          simp only [hz, hz', ↓reduceIte]
          rw [← ih b s₁ st₁]
          rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld b) s₁ st₁ with
            _ | ⟨s₂, st₂, τb, tb, db, pb⟩
          · rfl
          · simp only [Option.map_some, Option.bind_some]
            have hl := ih (.whileNZ g r b) s₂ st₂
            simp only [ofOld] at hl
            rw [← hl]
            rcases run tapeSpec (OCost.ofCost C) (tapeD tape) f
              (.whileNZ (ofOld g) r (ofOld b)) s₂ st₂ with
              _ | ⟨s₃, st₃, τl, tl, dl, pl⟩ <;> rfl
    | rand d =>
      simp only [ofOld, run_query, Caliper.run]
      simp [tapeD]
      rfl
    | memLoad d b i =>
      simp only [ofOld, run, Caliper.run]
      by_cases h : (s.regs i).toNat < (s.bufs b).size
      · have h' : ((s.toOld pos).regs i).toNat < ((s.toOld pos).bufs b).size := h
        simp only [h, h', ↓reduceDIte, Option.map_some]; rfl
      · have h' : ¬ ((s.toOld pos).regs i).toNat < ((s.toOld pos).bufs b).size := h
        simp only [h, h', ↓reduceDIte, Option.map_none]
    | memStore b i src =>
      simp only [ofOld, run, Caliper.run]
      by_cases h : (s.regs i).toNat < (s.bufs b).size
      · have h' : ((s.toOld pos).regs i).toNat < ((s.toOld pos).bufs b).size := h
        simp only [h, h', ↓reduceDIte, Option.map_some]; rfl
      · have h' : ¬ ((s.toOld pos).regs i).toNat < ((s.toOld pos).bufs b).size := h
        simp only [h, h', ↓reduceDIte, Option.map_none]
    | memPush b src =>
      simp only [ofOld, run, Caliper.run]
      by_cases h : (s.bufs b).size < s.caps b
      · have h' : ((s.toOld pos).bufs b).size < (s.toOld pos).caps b := h
        simp only [h, h', ↓reduceIte, ↓reduceDIte, Option.map_some]; rfl
      · have h' : ¬ ((s.toOld pos).bufs b).size < (s.toOld pos).caps b := h
        simp only [h, h', ↓reduceIte, ↓reduceDIte, Option.map_none]
    | _ => rfl

/-- `retryZero 0` on the tape `oneThenZero`, run by the oracle interpreter: register `0`
ends at `0`, the cursor at `2`, two draws are recorded, and the time is `4`, the number of
the old example (`2 * (n + 1)` at `n = 1`). Checked by `decide`. -/
example : (run tapeSpec (OCost.ofCost CostModel.unit) (tapeD oneThenZero) 10
    (ofOld (Caliper.retryZero 0)) (State.init 1) 0).map
    (fun r => ((r.1.regs 0).toNat, r.2.1, r.2.2.1, r.2.2.2.1)) =
      some (0, 2, [⟨.rand, [], [1]⟩, ⟨.rand, [], [0]⟩], 4) := by
  decide

/-- The interpreter's run is the derivation of `retryZero_replay`, certified by `run_sound`. -/
theorem retryZero_run_sound :
    Exec tapeSpec (OCost.ofCost CostModel.unit) (ofOld (Caliper.retryZero 0)) (State.init 1)
      [⟨.rand, [], [1]⟩, ⟨.rand, [], [0]⟩] ((State.init 1).setReg 0 0) 4 0 0 ∧
    trace (tapeD oneThenZero).toImpl 0 [⟨.rand, [], [1]⟩, ⟨.rand, [], [0]⟩] 2 = 1 := by
  obtain ⟨he, ht⟩ := retryZero_replay
  obtain ⟨f, hf⟩ := run_complete he (by rw [ht]; exact one_ne_zero)
  exact run_sound hf

/-- Old interpreter evaluations survive: the old `Caliper.run` of `retryZero 0` is read off the
new interpreter through `run_adequacy`. -/
example : (Caliper.run CostModel.unit oneThenZero 10 (Caliper.retryZero 0)
    (Caliper.State.init 1)).map (fun r => (r.1.tapePos, r.2.1)) = some (2, 4) := by
  rw [← State.toOld_ofOld (Caliper.State.init 1), ← run_adequacy]
  decide

end Caliper.Oracle
