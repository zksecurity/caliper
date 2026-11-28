import CaliperOracle.Loop
import CaliperOracle.TapeAdequacy

/-!
# Unbounded retry, re-proved with the Park rule

The first loop instance of the oracle prototype (step 11 of design §14), against the tape
instance of `CaliperOracle/Tape.lean`: the stateless uniform sampler `uniformImpl`, the
same constant that `ROReuse.sample2_spec`, `ROReuse.game_spec` and
`retryZero_spec_of_legacy` use, so the results here compose with those by `seq` and lift
along `Embed.inl uniformImpl _`.

* `Retry.retryZero r` is `ofOld (Caliper.retryZero r)` (`Retry.retryZero_eq_ofOld`, by
  `rfl`): the same program as the main library's.
* `Retry.retryZero_spec'`: for every price table, retry terminates almost surely with a
  zero in `r`, using no memory, in expected time at most `2^w * (C.query .rand + C.branch)`.
  Proved natively with a constant potential (`ProbTripleE.whileNZ`); the branch-price
  hypothesis of the Park rule is discharged by repricing (`wp_withCostModel`).
* `Retry.retryZero_spec_ofCost`: at an old cost table it is literally the statement of
  `retryZero_spec_of_legacy` (TapeAdequacy.lean), which transports `Caliper.retryZero_spec`
  through probabilistic adequacy: two independent proofs of one statement.
  `Retry.retryZero_spec_cursor` restates it against the counting sampler.
* `Retry.retry_then_sample` (`Examples/Composition.lean`, re-proved): retry followed by one
  more draw, with the old numbers (expected time 5 at `w = 1`, unit prices), and
  `Retry.retry_then_sample_uniform`: the draw after a random-length retry is uniform, with
  nothing conditioned on termination.
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {w : ℕ}

namespace Retry

theorem card_word : Fintype.card (Word w) = 2 ^ w := by
  rw [Fintype.card_congr Caliper.Word.equivFin, Fintype.card_fin]

/-- Retry until a sampled word is zero: `Caliper.retryZero`, with the draw as a call on the
tape port. No instruction reads the attempt count. -/
def retryZero (r : Reg) : Stmt TapeOp w := .whileNZ (.query .rand [r] []) r .skip

/-- One draw from the uniform sampler: a uniform average over the written word. -/
theorem wp_rand (C : OCost TapeOp) (r : Reg) (s : State w) (f : Outcome w → Unit → ℝ≥0∞) :
    wp tapeSpec (uniformImpl (w := w)) C (.query .rand [r] []) s () f =
      ∑ v : Word w, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * f (s.setReg r v, C.query .rand, 0, 0) () := by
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
  simp only [List.map_nil, tsum_fintype, Fintype.sum_unique, PUnit.default_eq_unit]
  rw [← hl.tsum_eq]
  · simp only [hval, tsum_fintype, tapeSpec_cod, List.length_singleton, ite_true,
      State.setRegs]
  · intro a ha
    by_contra hn
    apply ha
    simp only [hzero a (fun v hv => hn ⟨v, hv⟩), zero_mul]

/-- The retry bound: `2^w` attempts, each one draw and one branch. -/
noncomputable def retryBound (w : ℕ) (C : OCost TapeOp) : ℝ≥0∞ :=
  ((2 ^ w : ℕ) : ℝ≥0∞) * ((C.query .rand : ℝ≥0∞) + C.branch)

theorem retryBound_ne_top (C : OCost TapeOp) : retryBound w C ≠ ⊤ := by
  unfold retryBound
  exact ENNReal.mul_ne_top (by simp) (by simp)

/-- **The guard's expectation triple.** One draw costs `C.query .rand`; with probability
`1 - 2^-w` the loop goes round again, at the constant potential. The pre-expectation is
the potential itself: `q + br + (1 - 2^-w) · 2^w (q + br) = 2^w (q + br)`. -/
theorem rand_tripleE (C : OCost TapeOp) (r : Reg) :
    ProbTripleE tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (.query .rand [r] [])
      (fun _ _ => True) (fun _ _ => retryBound w C)
      (fun s _ => (C.branch : ℝ≥0∞) + if s.regs r = 0 then 0 else retryBound w C) 0 0 := by
  classical
  intro s st _
  set N : ℝ≥0∞ := ((2 ^ w : ℕ) : ℝ≥0∞) with hNdef
  have hN0 : N ≠ 0 := by simp [N]
  have hNt : N ≠ ⊤ := by simp [N]
  have hsum : ∀ x : ℝ≥0∞, ∑ _v : Word w, x = N * x := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul]
  constructor
  · rw [wp_rand]
    simp only [le_refl, and_self, ind_true, mul_one]
    rw [hsum]
    exact ENNReal.mul_inv_cancel hN0 hNt
  · rw [wp_rand]
    simp only [regs_setReg_self]
    set K : ℝ≥0∞ := (C.query .rand : ℝ≥0∞) + C.branch with hK
    have hX : retryBound w C = N * K := rfl
    have hz : ∑ v : Word w, (if v = 0 then (0 : ℝ≥0∞) else retryBound w C) =
        ((2 ^ w - 1 : ℕ) : ℝ≥0∞) * retryBound w C := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      simp only [ite_true, zero_add]
      rw [Finset.sum_congr rfl (fun v hv => by
            have h := Finset.ne_of_mem_erase hv
            split_ifs with h'
            · exact absurd h' h
            · rfl :
          ∀ v ∈ Finset.univ.erase (0 : Word w),
            (if v = 0 then (0 : ℝ≥0∞) else retryBound w C) = retryBound w C),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        card_word, nsmul_eq_mul]
    apply le_of_eq
    calc ∑ v : Word w, N⁻¹ * ((C.query .rand : ℝ≥0∞) +
            ((C.branch : ℝ≥0∞) + if v = 0 then 0 else retryBound w C))
        = ∑ v : Word w, (N⁻¹ * K + N⁻¹ * (if v = 0 then 0 else retryBound w C)) :=
          Finset.sum_congr rfl fun v _ => by rw [hK]; ring
      _ = N * (N⁻¹ * K) + N⁻¹ * (((2 ^ w - 1 : ℕ) : ℝ≥0∞) * retryBound w C) := by
          rw [Finset.sum_add_distrib, hsum, ← Finset.mul_sum, hz]
      _ = K + ((2 ^ w - 1 : ℕ) : ℝ≥0∞) * K := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hNt, one_mul, hX,
            show N⁻¹ * (((2 ^ w - 1 : ℕ) : ℝ≥0∞) * (N * K)) =
              ((2 ^ w - 1 : ℕ) : ℝ≥0∞) * K * (N⁻¹ * N) by ring,
            ENNReal.inv_mul_cancel hN0 hNt, mul_one]
      _ = ((1 + (2 ^ w - 1) : ℕ) : ℝ≥0∞) * K := by push_cast; ring
      _ = retryBound w C := by
          rw [hX, hNdef, show 1 + (2 ^ w - 1) = 2 ^ w from by
            have := Nat.one_le_two_pow (n := w); omega]

/-- The body (`skip`) restores the potential at no cost. -/
theorem skip_tripleE (C : OCost TapeOp) (r : Reg) :
    ProbTripleE tapeSpec (uniformImpl (w := w)) C (fun s _ => True ∧ s.regs r ≠ 0) .skip
      (fun _ _ => True) (fun _ _ => retryBound w C) (fun _ _ => retryBound w C) 0 0 := by
  intro s st _
  rw [wp_of_exec_nil (r := (s, 0, 0, 0)) .skip, wp_of_exec_nil (r := (s, 0, 0, 0)) .skip]
  simp

/-- `retryZero` as an expectation triple, from the Park rule with a constant potential
(`1 ≤ C.branch`, as the rule requires). -/
theorem retryZero_tripleE (C : OCost TapeOp) (r : Reg) (hbr : 1 ≤ C.branch) :
    ProbTripleE tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (retryZero r)
      (fun s _ => True ∧ s.regs r = 0) (fun _ _ => retryBound w C) (fun _ _ => 0) 0
      (max 0 (0 + 0)) :=
  ProbTripleE.whileNZ hbr (fun _ _ => retryBound w C) (fun _ _ => retryBound w C)
    (fun _ _ => retryBound w C) (fun _ _ => 0) (rand_tripleE C r) (skip_tripleE C r)
    (fun _ _ _ => le_rfl) (fun _ _ _ => retryBound_ne_top C) (by norm_num)

/-- **Almost-sure correctness of unbounded retry** (`Caliper.retryZero_spec`, re-proved
with the Park rule): for every price table and word width, retry terminates almost surely
with a zero in `r`, using no memory, in expected time at most
`2^w * (C.query .rand + C.branch)`. No branch-price hypothesis: the time half is the Park
bound under `C`, and the almost-sure half is the Park rule under `C` with one more unit per
branch, transported back along `wp_withCostModel` (a time-blind event has the same mass
under every price table). -/
theorem retryZero_spec' (C : OCost TapeOp) (r : Reg) :
    ProbTriple tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (retryZero r)
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (C.query .rand + C.branch) : ℝ≥0∞) 0 0 := by
  intro s st _
  constructor
  · let C' : OCost TapeOp := { C with branch := C.branch + 1 }
    have hm := ProbTripleE.whileNZ_mass (S := tapeSpec) (I := uniformImpl (w := w)) (C := C')
      (Inv := fun _ _ => True) (J := fun _ _ => True) (V := fun _ _ => retryBound w C')
      (Vg := fun _ _ => retryBound w C') (Vb := fun _ _ => retryBound w C')
      (G := fun _ _ => 0) (show 1 ≤ C'.branch from Nat.le_add_left 1 _)
      (rand_tripleE C' r) (skip_tripleE C' r) (fun _ _ _ => le_rfl)
      (fun _ _ _ => retryBound_ne_top C') (by norm_num) s st trivial
    refine (wp_withCostModel (S := tapeSpec) (uniformImpl (w := w)) C C' (retryZero r) s st
      (fun s' d p _ => ind (s'.regs r = 0 ∧ d ≤ 0 ∧ p ≤ 0))).trans (Eq.trans ?_ hm)
    congr 1; funext r' σ'
    simp
  · have ht := ProbTripleE.whileNZ_time (S := tapeSpec) (I := uniformImpl (w := w)) (C := C)
      (Inv := fun _ _ => True) (J := fun _ _ => True) (V := fun _ _ => retryBound w C)
      (Vg := fun _ _ => retryBound w C) (Vb := fun _ _ => retryBound w C)
      (G := fun _ _ => 0) (rand_tripleE C r) (skip_tripleE C r) (fun _ _ _ => le_rfl) s st
      trivial
    simpa [retryBound, retryZero] using ht

/-! ## Agreement with the main library -/

/-- The oracle program is the main library's, translated. -/
theorem retryZero_eq_ofOld (r : Reg) :
    (retryZero r : Stmt TapeOp w) = ofOld (Caliper.retryZero r) := rfl

/-- At an old cost table, the Park-rule result is exactly the statement that
`retryZero_spec_of_legacy` obtains from `Caliper.retryZero_spec` by adequacy. -/
theorem retryZero_spec_ofCost (C : CostModel) (r : Reg) :
    ProbTriple tapeSpec uniformImpl (OCost.ofCost C) (fun _ _ => True)
      (ofOld (Caliper.retryZero (w := w) r))
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (C.rand + C.branch) : ℝ≥0∞) 0 0 :=
  retryZero_spec' (OCost.ofCost C) r

/-- The same spec against the counting sampler `uniformCursor`. -/
theorem retryZero_spec_cursor (C : OCost TapeOp) (r : Reg) :
    ProbTriple tapeSpec uniformCursor C (fun _ _ => True) (retryZero r : Stmt TapeOp w)
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (C.query .rand + C.branch) : ℝ≥0∞) 0 0 :=
  ProbTriple.uniformCursor_iff.mpr (retryZero_spec' (w := w) C r)

/-! ## Composition (`Examples/Composition.lean`) -/

/-- One draw into `d`, keeping a fact about a register `r ≠ d`. -/
theorem rand_keep (C : OCost TapeOp) {r d : Reg} (hrd : r ≠ d) (v : Word w) :
    ProbTriple tapeSpec uniformImpl C (fun s _ => s.regs r = v) (.query .rand [d] [])
      (fun s _ => s.regs r = v) (C.query .rand) 0 0 := by
  refine ProbTriple.query_of_lossless uniformImpl_lossless rfl rfl (List.nodup_singleton d) ?_
  intro s _ hs a _ _ _
  rw [regs_setRegs_of_not_mem _ _ (by simpa using hrd)]
  exact hs

/-- **`retry_then_sample`** (`Examples/Composition.lean`), re-proved natively: a retrying
caller consumes an unbounded number of words, the callee draws once more, and the expected
costs add to the old number, `5` at `w = 1` with unit prices. -/
theorem retry_then_sample :
    ProbTriple tapeSpec uniformImpl OCost.unit (fun _ _ => True)
      (.seq (retryZero 0) (.query .rand [1] []) : Stmt TapeOp 1)
      (fun s _ => s.regs 0 = 0) 5 0 0 := by
  have h := (retryZero_spec' (w := 1) OCost.unit 0).seq (rand_keep OCost.unit (r := 0) (d := 1) (by decide) 0)
  refine h.conseq (fun _ _ h => h) (fun _ _ h => h) ?_ (by simp) (by simp)
  simp only [OCost.unit_query, OCost.unit_toCostModel]
  norm_num [CostModel.unit]

/-- **The next sample is uniform after a random-length retry**, without conditioning on
termination (the second example of `Examples/Composition.lean`): the probability that the
draw after `retryZero 0` equals `v` is `1/2` at `w = 1`. -/
theorem retry_then_sample_uniform (s : State 1) (v : Word 1) :
    wp tapeSpec uniformImpl OCost.unit
      (.seq (retryZero 0) (.query .rand [1] []) : Stmt TapeOp 1) s ()
      (fun r _ => ind (r.1.regs 1 = v)) = 2⁻¹ := by
  classical
  rw [wp_seq]
  have hin : ∀ (r₁ : Outcome 1) (σ₁ : Unit),
      wp tapeSpec uniformImpl OCost.unit (.query .rand [1] []) r₁.1 σ₁
        (fun r₂ _ => ind ((seqOut r₁ r₂).1.regs 1 = v)) = 2⁻¹ := by
    intro r₁ σ₁
    cases σ₁
    rw [wp_rand]
    simp only [seqOut, regs_setReg_self]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [ind, hu]) (by simp)]
    simp [ind]
  simp_rw [hin]
  have hmass : wp tapeSpec uniformImpl OCost.unit (retryZero 0 : Stmt TapeOp 1) s ()
      (fun _ _ => 1) = 1 := by
    refine le_antisymm wp_one_le_one ?_
    exact ((retryZero_spec' (w := 1) OCost.unit 0) s () trivial).1.symm.le.trans
      (wp_mono fun _ _ => ind_le_one _)
  rw [show (fun (_ : Outcome 1) (_ : Unit) => (2⁻¹ : ℝ≥0∞)) = fun _ _ => 2⁻¹ * 1 from by
    simp, wp_const_mul, hmass, mul_one]

end Retry

end Caliper.Oracle
