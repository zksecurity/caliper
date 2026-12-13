import Caliper.ProbTriple

/-!
# The uniform tape

The random tape is one implementation of the tape interface `tapeSpec` (`rand : 0 → 1`):
there is no tape measure and no cursor in the machine state, only implementations of one
oracle.

* **Words.** `Word w` is a finite type with `2 ^ w` elements (`Word.card`), and
  `uniformPMF w` is the uniform law on it.
* **Three implementations of one oracle.** `uniformImpl` (hidden state `Unit`) is the
  stateless uniform sampler: independence of successive draws is a property of the
  implementation, so the cursor disappears. `uniformCursor` (hidden state `ℕ`) is the same
  sampler counting its calls. A fixed tape is the deterministic `tapeD tape` (`Tape.lean`),
  whose hidden state is the cursor.
* **Weights.** `trace_uniform`: a transcript of `k` well-shaped draws weighs `(2^w)⁻¹ ^ k`.
  `trace_uniformCursor`: the counting sampler weighs the same and its cursor advances by
  exactly the number of draws; `wpT_uniformCursor` and `ProbTriple.uniformCursor_iff` move
  every expectation and every cursor-blind spec between the two.
* **One draw.** `wp_rand`: the expectation of a draw is the uniform average over the
  written word; `ProbTriple.rand`: the draw rule (every word must establish the
  postcondition), at time `1`.
-/

open scoped ENNReal

namespace Caliper

variable {ι : Type} {w : ℕ}

/-! ## Words -/

/-- Words have exactly `2^w` possible values. -/
def Word.equivFin : Word w ≃ Fin (2 ^ w) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance : Fintype (Word w) := Fintype.ofEquiv (Fin (2 ^ w)) Word.equivFin.symm

@[simp] theorem Word.card : Fintype.card (Word w) = 2 ^ w :=
  (Fintype.card_congr Word.equivFin).trans (Fintype.card_fin _)

/-! ## The tape implementations -/

/-- The uniform weights on `w`-bit words sum to one. -/
theorem Word.sum_uniform : ∑ _v : Word w, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Word.card, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- The uniform law on `w`-bit words, the minimal word law of the probabilistic layer. -/
noncomputable def uniformPMF (w : ℕ) : PMF (Word w) :=
  PMF.ofFintype (fun _ => ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) Word.sum_uniform

theorem uniformPMF_apply (v : Word w) : uniformPMF w v = ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := rfl

/-- Every word has positive probability. -/
@[simp] theorem uniformPMF_support : (uniformPMF w).support = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff, uniformPMF_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- **The uniform tape as a stateless sampler.** Every draw is a fresh uniform word; the
cursor is gone, because independence of successive answers is a property of the
implementation, not of a position in a tape. -/
noncomputable def uniformImpl : Impl TapeOp Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

/-- **The uniform sampler with a cursor.** The same law, counting its calls in the hidden
state: a cursor, as on a fixed tape (`tapeD`). -/
noncomputable def uniformCursor : Impl TapeOp ℕ w :=
  fun _ _ n => (uniformPMF w).map fun v => some ([v], n + 1)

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
theorem wpT_uniformCursor (S : OSpec TapeOp) (C : CostModel) (c : Stmt TapeOp w)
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
theorem wp_uniformCursor (S : OSpec TapeOp) (C : CostModel) (c : Stmt TapeOp w)
    (s : State w) (n : ℕ) (f : Outcome w → ℝ≥0∞) :
    wp S uniformCursor C c s n (fun r _ => f r) = wp S uniformImpl C c s () (fun r _ => f r) :=
  wpT_uniformCursor S C c s n _

/-- **Cursor vs no cursor, at the level of specifications** (`uniformCursor_abstract` of the
design): a spec proved against the stateless sampler holds against the counting one, from
every cursor. -/
theorem ProbTriple.uniformCursor_abstract {S : OSpec TapeOp} {C : CostModel}
    {P Q : State w → Unit → Prop} {c : Stmt TapeOp w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S uniformImpl C P c Q T D M) :
    ProbTriple S uniformCursor C (fun s _ => P s ()) c (fun s _ => Q s ()) T D M := by
  intro s n hs
  obtain ⟨h1, h2⟩ := h s () hs
  refine ⟨?_, ?_⟩
  · rw [wp, wpT_uniformCursor]; exact h1
  · rw [wp, wpT_uniformCursor]; exact h2

/-- The two samplers satisfy the same cursor-blind specifications. -/
theorem ProbTriple.uniformCursor_iff {S : OSpec TapeOp} {C : CostModel}
    {P Q : State w → Prop} {c : Stmt TapeOp w} {T : ℝ≥0∞} {D M : ℤ} :
    ProbTriple S uniformCursor C (fun s _ => P s) c (fun s _ => Q s) T D M ↔
      ProbTriple S uniformImpl C (fun s _ => P s) c (fun s _ => Q s) T D M := by
  constructor
  · intro h s u hs
    obtain ⟨h1, h2⟩ := h s 0 hs
    rw [wp, wpT_uniformCursor] at h1 h2
    exact ⟨h1, h2⟩
  · exact ProbTriple.uniformCursor_abstract

/-! ## One draw -/

/-- One draw from the uniform sampler: a uniform average over the written word. -/
theorem wp_rand (C : CostModel) (r : Reg) (s : State w) (f : Outcome w → Unit → ℝ≥0∞) :
    wp tapeSpec (uniformImpl (w := w)) C (Stmt.rand r) s () f =
      ∑ v : Word w, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * f (s.setReg r v, 1, 0, 0) () := by
  classical
  have hval : ∀ v : Word w, uniformImpl (w := w) TapeOp.rand [] () (some ([v], ())) =
      ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
    intro v
    rw [uniformImpl_apply]
    simp
  have hzero : ∀ a : List (Word w), (∀ v, [v] ≠ a) →
      uniformImpl (w := w) TapeOp.rand [] () (some (a, ())) = 0 := by
    intro a ha
    rw [uniformImpl_apply]
    split_ifs with hlen
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
      exact absurd rfl (ha v)
    · rfl
  have hl : Function.Injective (fun v : Word w => [v]) := fun a b h => by simpa using h
  rw [wp_query _ s () rfl rfl (List.nodup_singleton r)]
  simp only [hasTape_tapeOp, List.map_nil, tsum_fintype, Fintype.sum_unique,
    PUnit.default_eq_unit]
  rw [← hl.tsum_eq]
  · simp only [hval, tsum_fintype, tapeSpec_cod, List.length_singleton, ite_true,
      State.setRegs]
  · intro a ha
    by_contra hn
    apply ha
    simp only [hzero a (fun v hv => hn ⟨v, hv⟩), zero_mul]

/-- **The draw rule.** One draw from the uniform sampler: every word written into `d` must
establish the postcondition. Time `1`, memory-neutral. -/
protected theorem ProbTriple.rand {C : CostModel} {P Q : State w → Unit → Prop} {d : Reg}
    (h : ∀ s, P s () → ∀ v : Word w, Q (s.setReg d v) ()) :
    ProbTriple tapeSpec uniformImpl C P (Stmt.rand d) Q 1 0 0 := by
  refine ProbTriple.query_of_lossless uniformImpl_lossless rfl rfl (List.nodup_singleton d) ?_
  rintro s ⟨⟩ hs a ⟨⟩ _ hl
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
  exact h s hs v

end Caliper
