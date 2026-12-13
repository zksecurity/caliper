import Caliper.Loop
import Caliper.Uniform
import Caliper.Geometric

/-!
# Unbounded retry on the uniform tape

`retryZero r` draws until it sees zero. It can diverge on a fixed tape, but terminates
almost surely against the uniform sampler `uniformImpl`. Everything here is proved natively
in the oracle semantics, with no tape measure:

* `retryZero_spec`: for every cost table, retry terminates almost surely with a zero in
  `r`, using no memory, in expected time at most `2^w * (1 + C.branch)` (one call and one
  branch per attempt). Proved with the Park rule and a constant potential
  (`ProbTripleE.whileNZ`); the branch-cost hypothesis of the rule is discharged by repricing
  (`wp_withCostModel`). `retryZero_spec_cursor` restates it against the counting sampler.
* `retryZero_timeProb`: the running time is exactly geometric, `(n + 1)` attempts with
  probability `(1 - 2^-w)^n · 2^-w`, by the loop unfolding law; hence the expected time is
  exactly the bound (`retryZero_expect`), and the termination mass is one
  (`retryZero_almostSure`). The same facts on the runtime law: `retryZero_timePMF`,
  `retryZero_timePMF_top`, `retryZero_timePMF_expect`.
* Fixed tapes (`tapeD`): `retryZero_tapeD` and its converse `retryZero_tapeD_inv` give the
  exact run when the first zero at or after the cursor is at offset `n` (`n + 1` draws,
  time `(n + 1) · (1 + C.branch)`, cursor `pos + n + 1`); `retryZero_no_zero`: on a tape
  with no zero word no terminating run is replayed, and the interpreter returns nothing at
  any fuel.
* Composition: `retry_then_sample`, a retrying caller followed by one more draw, with
  expected time `5` at `w = 1` under unit costs, and `retry_then_sample_uniform`: the draw
  after a random-length retry is uniform, with nothing conditioned on termination.
-/

open scoped ENNReal

namespace Caliper

variable {ι : Type} {w : ℕ}

/-- Retry until a sampled word is zero. No instruction reads the attempt count. Generic in
the oracle type: it draws from whatever tape oracle the world designates. -/
def retryZero [HasTape ι] (r : Reg) : Stmt ι w := .whileNZ (Stmt.rand r) r .skip

/-- Every attempt costs at least one call and one branch. -/
theorem Exec.retryZero_time_ge [HasTape ι] {S : OSpec ι} {C : CostModel} {r : Reg}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C (retryZero r) s τ s' t d p) : 1 + C.branch ≤ t := by
  unfold retryZero at h
  cases h with
  | while_done hg _ =>
    obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := Exec.query_iff.mp hg
    omega
  | while_step hg _ _ _ =>
    obtain ⟨-, -, -, -, -, -, -, rfl, -⟩ := Exec.query_iff.mp hg
    omega

/-! ## Uniform-sum arithmetic -/

/-- `(2^w - 1) / 2^w = 1 - 2^-w`. -/
theorem card_pred_mul_inv :
    ((2 ^ w - 1 : ℕ) : ℝ≥0∞) * ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ = 1 - ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.natCast_sub, ENNReal.sub_mul (fun _ _ => by simp), Nat.cast_one, one_mul,
    ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- A uniform average of a two-valued function of the word, zero versus nonzero. -/
theorem sum_uniform_ite_zero (A B : ℝ≥0∞) :
    ∑ v : Word w, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * (if v = 0 then A else B) =
      ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * A + (1 - ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) * B := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ite_eq_left rfl,
    Finset.sum_congr rfl (fun v hv => by rw [ite_eq_right (Finset.ne_of_mem_erase hv)] :
      ∀ v ∈ Finset.univ.erase (0 : Word w),
        ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * (if v = 0 then A else B) = ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * B),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Word.card, nsmul_eq_mul, ← mul_assoc, card_pred_mul_inv]

/-! ## The specification -/

/-- The retry bound: `2^w` attempts, each one call and one branch. -/
noncomputable def retryBound (w : ℕ) (C : CostModel) : ℝ≥0∞ :=
  ((2 ^ w : ℕ) : ℝ≥0∞) * (1 + C.branch)

theorem retryBound_ne_top (C : CostModel) : retryBound w C ≠ ⊤ := by
  unfold retryBound
  exact ENNReal.mul_ne_top (by simp) (by simp)

/-- **The guard's expectation triple.** One draw costs `1`; with probability `1 - 2^-w`
the loop goes round again, at the constant potential. The pre-expectation is the potential
itself: `1 + br + (1 - 2^-w) · 2^w (1 + br) = 2^w (1 + br)`. -/
theorem rand_tripleE (C : CostModel) (r : Reg) :
    ProbTripleE tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (Stmt.rand r)
      (fun _ _ => True) (fun _ _ => retryBound w C)
      (fun s _ => (C.branch : ℝ≥0∞) + if s.regs r = 0 then 0 else retryBound w C) 0 0 := by
  classical
  intro s st _
  set N : ℝ≥0∞ := ((2 ^ w : ℕ) : ℝ≥0∞) with hNdef
  have hN0 : N ≠ 0 := by simp [N]
  have hNt : N ≠ ⊤ := by simp [N]
  constructor
  · rw [wp_rand]
    simp only [le_refl, and_self, ind_true, mul_one]
    exact Word.sum_uniform
  · rw [wp_rand]
    simp only [regs_setReg_self, Nat.cast_one]
    have hX : retryBound w C = N * (1 + C.branch) := rfl
    have h1N : (1 : ℝ≥0∞) ≤ N := Nat.one_le_cast.mpr Nat.one_le_two_pow
    have hle : N⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr h1N
    have ha : (1 + C.branch : ℝ≥0∞) ≠ ⊤ := by simp
    refine le_of_eq ?_
    calc ∑ v : Word w, N⁻¹ * (1 + ((C.branch : ℝ≥0∞) + if v = 0 then 0 else retryBound w C))
        = ∑ v : Word w, N⁻¹ * (if v = 0 then (1 + C.branch : ℝ≥0∞)
            else 1 + C.branch + retryBound w C) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      _ = N⁻¹ * (1 + C.branch) + (1 - N⁻¹) * (1 + C.branch + retryBound w C) :=
          sum_uniform_ite_zero _ _
      _ = (N⁻¹ + (1 - N⁻¹)) * (1 + C.branch) + (1 - N⁻¹) * N * (1 + C.branch) := by
          rw [hX]; ring
      _ = (1 + C.branch) + (N - 1) * (1 + C.branch) := by
          rw [add_tsub_cancel_of_le hle, one_mul, ENNReal.sub_mul (fun _ _ => hNt), one_mul,
            ENNReal.inv_mul_cancel hN0 hNt]
      _ = retryBound w C := by
          rw [ENNReal.sub_mul (fun _ _ => ha), one_mul,
            add_tsub_cancel_of_le (le_mul_of_one_le_left zero_le h1N), hX]

/-- The body (`skip`) restores the potential at no cost. -/
theorem skip_tripleE (C : CostModel) (r : Reg) :
    ProbTripleE tapeSpec (uniformImpl (w := w)) C (fun s _ => True ∧ s.regs r ≠ 0) .skip
      (fun _ _ => True) (fun _ _ => retryBound w C) (fun _ _ => retryBound w C) 0 0 := by
  intro s st _
  rw [wp_of_exec_nil (r := (s, 0, 0, 0)) .skip, wp_of_exec_nil (r := (s, 0, 0, 0)) .skip]
  simp

/-- **Almost-sure correctness of unbounded retry**: for every cost table and word width,
retry terminates almost surely with a zero in `r`, using no memory, in expected time at
most `2^w * (1 + C.branch)`. No branch-cost hypothesis: the time half is the Park bound
under `C`, and the almost-sure half is the Park rule under `C` with one more unit per
branch, transported back along `wp_withCostModel` (a time-blind event has the same mass
under every cost table). -/
theorem retryZero_spec (C : CostModel) (r : Reg) :
    ProbTriple tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (retryZero r)
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (1 + C.branch) : ℝ≥0∞) 0 0 := by
  intro s st _
  constructor
  · let C' : CostModel := { C with branch := C.branch + 1 }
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

/-- The same spec against the counting sampler `uniformCursor`. -/
theorem retryZero_spec_cursor (C : CostModel) (r : Reg) :
    ProbTriple tapeSpec uniformCursor C (fun _ _ => True) (retryZero r : Stmt TapeOp w)
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (1 + C.branch) : ℝ≥0∞) 0 0 :=
  ProbTriple.uniformCursor_iff.mpr (retryZero_spec (w := w) C r)

/-- Retry terminates with probability one: the termination mass is one. -/
theorem retryZero_almostSure (C : CostModel) (r : Reg) (s : State w) :
    wp tapeSpec uniformImpl C (retryZero r) s () (fun _ _ => 1) = 1 :=
  le_antisymm wp_one_le_one (((retryZero_spec (w := w) C r) s () trivial).1.symm.le.trans
    (wp_mono fun _ _ => ind_le_one _))

/-! ## The exact time law -/

/-- **The running time is geometric.** Retry takes exactly `n + 1` attempts, time
`(n + 1) (1 + C.branch)`, with probability `(1 - 2^-w)^n · 2^-w`. By the loop unfolding law
(`wp_while`) and induction on `n`; no tape events. -/
theorem retryZero_timeProb (C : CostModel) (r : Reg) (n : ℕ) (s : State w) :
    wp tapeSpec uniformImpl C (retryZero r) s ()
        (fun o _ => ind (o.2.1 = (n + 1) * (1 + C.branch))) =
      (1 - ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) ^ n * ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  -- one unfolding: the first draw, then a stop or the rest of the loop
  have hstep : ∀ (m : ℕ) (s : State w),
      wp tapeSpec uniformImpl C (retryZero r) s () (fun o _ => ind (o.2.1 = m)) =
        ∑ v : Word w, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * (if v = 0 then ind (1 + C.branch = m) else
          wp tapeSpec uniformImpl C (retryZero r) (s.setReg r v) ()
            (fun o _ => ind (1 + C.branch + o.2.1 = m))) := by
    intro m s
    conv_lhs => rw [retryZero, wp_while, wp_rand]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [regs_setReg_self]
    split_ifs with hv
    · simp [doneOut]
    · rw [wp_of_exec_nil (r := (s.setReg r v, 0, 0, 0)) .skip]
      simp only [stepOut, add_zero]
      rfl
  -- a run takes at least one attempt
  have hpos : ∀ s : State w, wp tapeSpec uniformImpl C (retryZero r) s ()
      (fun o _ => ind (1 + C.branch + o.2.1 = 1 + C.branch)) = 0 := by
    intro s
    refine le_antisymm ((wpT_mono_support (g := fun _ _ _ => 0) fun τ o σ' he _ => ?_).trans
      (wpT_const_le 0)) zero_le
    have := he.retryZero_time_ge
    show ind _ ≤ 0
    rw [ind_false (by omega)]
  induction n generalizing s with
  | zero =>
    rw [show (0 + 1) * (1 + C.branch) = 1 + C.branch by ring, hstep]
    simp_rw [hpos]
    rw [ind_true trivial, sum_uniform_ite_zero]
    simp
  | succ n ih =>
    rw [hstep]
    have hshift : ∀ s' : State w, wp tapeSpec uniformImpl C (retryZero r) s' ()
        (fun o _ => ind (1 + C.branch + o.2.1 = (n + 1 + 1) * (1 + C.branch))) =
        (1 - ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) ^ n * ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
      intro s'
      rw [← ih s']
      congr 1; funext o _
      congr 1
      apply propext
      constructor <;> intro h <;> nlinarith
    simp_rw [hshift]
    rw [ind_false (by nlinarith), sum_uniform_ite_zero]
    ring

/-- **The expected time is exactly the bound**: `2^w · (1 + C.branch)`. The upper bound
is `retryZero_spec`; the lower bound sums the geometric law of `retryZero_timeProb`. -/
theorem retryZero_expect (C : CostModel) (r : Reg) (s : State w) :
    wp tapeSpec uniformImpl C (retryZero r) s () (fun o _ => (o.2.1 : ℝ≥0∞)) =
      ((2 ^ w : ℕ) : ℝ≥0∞) * (1 + C.branch) := by
  classical
  refine le_antisymm (((retryZero_spec (w := w) C r) s () trivial).2) ?_
  have hK1 : 1 ≤ 1 + C.branch := Nat.le_add_right 1 _
  -- pointwise, the time dominates its decomposition by attempt counts
  have hpt : ∀ t : ℕ, ∑' n : ℕ, ind (t = (n + 1) * (1 + C.branch)) *
      (((n + 1) * (1 + C.branch) : ℕ) : ℝ≥0∞) ≤ t := by
    intro t
    by_cases h : ∃ n, t = (n + 1) * (1 + C.branch)
    · obtain ⟨n, rfl⟩ := h
      rw [tsum_eq_single n]
      · simp
      · intro m hm
        rw [ind_false, zero_mul]
        intro he
        exact hm (by nlinarith)
    · push Not at h
      simp [ind_false (h _)]
  calc ((2 ^ w : ℕ) : ℝ≥0∞) * (1 + C.branch)
      = ∑' n : ℕ, (1 - ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) ^ n * ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ *
          (((n + 1) * (1 + C.branch) : ℕ) : ℝ≥0∞) := by
        rw [geometric_cost (2 ^ w) (1 + C.branch) (by positivity)]; push_cast; rfl
    _ = ∑' n : ℕ, wp tapeSpec uniformImpl C (retryZero r) s ()
          (fun o _ => ind (o.2.1 = (n + 1) * (1 + C.branch)) *
            (((n + 1) * (1 + C.branch) : ℕ) : ℝ≥0∞)) := by
        congr 1; funext n
        rw [← retryZero_timeProb C r n s, mul_comm, ← wp_const_mul]
        congr 1; funext o _
        rw [mul_comm]
    _ = wp tapeSpec uniformImpl C (retryZero r) s ()
          (fun o _ => ∑' n : ℕ, ind (o.2.1 = (n + 1) * (1 + C.branch)) *
            (((n + 1) * (1 + C.branch) : ℕ) : ℝ≥0∞)) :=
        (wp_tsum _).symm
    _ ≤ _ := wp_mono fun o _ => hpt o.2.1

/-- The runtime law of retry: each finite atom is geometric. -/
theorem retryZero_timePMF (C : CostModel) (r : Reg) (s : State w) (n : ℕ) :
    runTimePMF tapeSpec uniformImpl C (retryZero r) s () (((n + 1) * (1 + C.branch) : ℕ) : ℕ∞) =
      (1 - ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) ^ n * ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [runTimePMF_coe, retryZero_timeProb]

/-- The runtime law of retry has no atom at `⊤`. -/
theorem retryZero_timePMF_top (C : CostModel) (r : Reg) (s : State w) :
    runTimePMF tapeSpec uniformImpl C (retryZero r) s () ⊤ = 0 :=
  runTimePMF_top_eq_zero_iff.mpr (retryZero_almostSure C r s)

/-- The expected running time, read off the runtime law, is exactly `2^w · (1 + C.branch)`. -/
theorem retryZero_timePMF_expect (C : CostModel) (r : Reg) (s : State w) :
    (runTimePMF tapeSpec uniformImpl C (retryZero r) s ()).expect ENat.toENNReal =
      ((2 ^ w : ℕ) : ℝ≥0∞) * (1 + C.branch) := by
  rw [runTimePMF_expect, retryZero_almostSure, tsub_self, zero_mul, add_zero]
  simpa using retryZero_expect C r s

/-! ## Fixed tapes -/

/-- **Retry on a fixed tape, exactly** (the old `retryZero_exec`): if the first zero at or
after the cursor `pos` is the word at `pos + n`, retry terminates after `n + 1` draws,
replayed by the tape up to cursor `pos + n + 1`, with zero in `r` and nothing else changed,
in time `(n + 1) · (1 + C.branch)`, memory-neutral. -/
theorem retryZero_tapeD (C : CostModel) (r : Reg) {tape : RandomTape w} {n : ℕ} :
    ∀ (s : State w) (pos : ℕ), (∀ i < n, tape (pos + i) ≠ 0) → tape (pos + n) = 0 →
    ∃ τ, Exec tapeSpec C (retryZero r) s τ (s.setReg r 0) ((n + 1) * (1 + C.branch)) 0 0 ∧
      (tapeD tape).replay pos τ = some (pos + n + 1) := by
  induction n with
  | zero =>
    intro s pos _ hz
    refine ⟨[⟨.rand, [], [tape pos]⟩], ?_, ?_⟩
    · have he := Exec.while_done (b := .skip) (c := r) (Exec.rand (S := tapeSpec) (C := C) (d := r)
        (s := s) rfl rfl (tape pos)) (by simpa using hz)
      rw [← hz]
      simpa [retryZero] using he
    · simp [DImpl.replay]
  | succ n ih =>
    intro s pos hne hz
    have h0 : tape pos ≠ 0 := by simpa using hne 0 (by omega)
    obtain ⟨τ, he, hrep⟩ := ih (s.setReg r (tape pos)) (pos + 1)
      (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hne (i + 1) (by omega))
      (by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hz)
    refine ⟨[⟨.rand, [], [tape pos]⟩] ++ [] ++ τ, ?_, ?_⟩
    · have he' := Exec.while_step (Exec.rand (S := tapeSpec) (C := C) (d := r) (s := s) rfl rfl
        (tape pos)) (by simpa using h0) Exec.skip he
      have hss : (s.setReg r (tape pos)).setReg r 0 = s.setReg r 0 := by
        simp only [State.setReg]; congr 1; funext x; split_ifs <;> rfl
      rw [hss] at he'
      convert he' using 2 <;> first | rfl | (simp; done) | ring
    · rw [List.append_nil, DImpl.replay_append, replay_tapeD_cons]
      simp only [DImpl.replay, ↓reduceIte, Option.bind_some]
      rw [hrep]; congr 1; omega

/-- **Every replayed run of retry is a first-zero run** (the old
`retryZero_exec_firstZero`): a terminating run of retry that the tape replays from `pos`
stops at the first zero at or after `pos`, and its state, time and cursor are those of
`retryZero_tapeD`. -/
theorem retryZero_tapeD_inv {C : CostModel} {r : Reg} {tape : RandomTape w} {s s' : State w}
    {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ} (he : Exec tapeSpec C (retryZero r) s τ s' t d p)
    {pos pos' : ℕ} (hrep : (tapeD tape).replay pos τ = some pos') :
    ∃ n, (∀ i < n, tape (pos + i) ≠ 0) ∧ tape (pos + n) = 0 ∧ s' = s.setReg r 0 ∧
      t = (n + 1) * (1 + C.branch) ∧ pos' = pos + n + 1 := by
  have aux : ∀ {c : Stmt TapeOp w} {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ}
      {d p : ℤ}, Exec tapeSpec C c s τ s' t d p → c = retryZero r →
      ∀ pos pos', (tapeD tape).replay pos τ = some pos' →
      ∃ n, (∀ i < n, tape (pos + i) ≠ 0) ∧ tape (pos + n) = 0 ∧ s' = s.setReg r 0 ∧
        t = (n + 1) * (1 + C.branch) ∧ pos' = pos + n + 1 := by
    intro c s s' τ t d p he
    induction he with
    | while_done hg hz =>
      intro hc pos pos' hrep
      simp only [retryZero, Stmt.whileNZ.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨v, rfl, rfl, rfl, -, -⟩ := (Exec.rand_iff rfl rfl).mp hg
      simp only [regs_setReg_self] at hz
      subst hz
      rw [replay_tapeD_cons] at hrep
      split_ifs at hrep with hv
      · simp only [DImpl.replay, Option.some.injEq] at hrep
        simp only [List.cons.injEq, and_true] at hv
        exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _), by simpa using hv, rfl, by ring,
          by omega⟩
    | while_step hg hnz hb _ _ _ ihl =>
      intro hc pos pos' hrep
      simp only [retryZero, Stmt.whileNZ.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨v, rfl, rfl, rfl, -, -⟩ := (Exec.rand_iff rfl rfl).mp hg
      cases hb
      rw [List.append_nil, DImpl.replay_append, replay_tapeD_cons] at hrep
      split_ifs at hrep with hv
      swap
      · simp at hrep
      simp only [List.cons.injEq, and_true] at hv
      subst hv
      simp only [DImpl.replay, Option.bind_some] at hrep
      obtain ⟨n, hne, hz, rfl, rfl, rfl⟩ := ihl rfl (pos + 1) pos' hrep
      simp only [regs_setReg_self] at hnz
      refine ⟨n + 1, fun i hi => ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using hz, ?_,
        by ring, by omega⟩
      · cases i with
        | zero => simpa using hnz
        | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using hne i (by omega)
      · simp only [State.setReg]; congr 1; funext x; split_ifs <;> rfl
    | _ => intro hc; cases hc
  exact aux he rfl pos pos' hrep


/-- **A tape with no zero never safely terminates**, despite almost-sure termination
against the uniform sampler: no terminating run of retry is replayed by the fixed tape,
from any cursor. -/
theorem retryZero_no_zero {C : CostModel} {r : Reg} {tape : RandomTape w}
    (h : ∀ i, tape i ≠ 0) {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ}
    (he : Exec tapeSpec C (retryZero r) s τ s' t d p) (pos : ℕ) :
    (tapeD tape).replay pos τ = none := by
  have aux : ∀ {c : Stmt TapeOp w} {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ}
      {d p : ℤ}, Exec tapeSpec C c s τ s' t d p → c = retryZero r →
      ∀ pos, (tapeD tape).replay pos τ = none := by
    intro c s s' τ t d p he
    induction he with
    | while_done hg hz =>
      intro hc pos
      simp only [retryZero, Stmt.whileNZ.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨-, -, -, ans, hl, rfl, rfl, -⟩ := Exec.query_iff.mp hg
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
      simp only [setRegs_singleton, regs_setReg_self] at hz
      subst hz
      rw [replay_tapeD_cons, ite_eq_right (by simpa using h pos)]
    | while_step hg _ hb _ _ _ ihl =>
      intro hc pos
      simp only [retryZero, Stmt.whileNZ.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      obtain ⟨-, -, -, ans, hl, rfl, rfl, -⟩ := Exec.query_iff.mp hg
      cases hb
      rw [List.append_nil, DImpl.replay_append, replay_tapeD_cons]
      split_ifs
      · exact ihl rfl (pos + 1)
      · rfl
    | _ => intro hc; cases hc
  exact aux he rfl pos

/-- On a tape with no zero, the interpreter returns nothing at any fuel. -/
theorem run_retryZero_no_zero {C : CostModel} {r : Reg} {tape : RandomTape w}
    (h : ∀ i, tape i ≠ 0) (f : ℕ) (s : State w) (pos : ℕ) :
    run tapeSpec C (tapeD tape) f (retryZero r) s pos = none := by
  cases hr : run tapeSpec C (tapeD tape) f (retryZero r) s pos with
  | none => rfl
  | some x =>
    obtain ⟨s', st', τ, t, d, p⟩ := x
    obtain ⟨he, hrep⟩ := run_sound f hr
    rw [retryZero_no_zero h he pos] at hrep
    cases hrep

/-! ## Composition -/

/-- One draw into `d`, keeping a fact about a register `r ≠ d`. -/
theorem rand_keep (C : CostModel) {r d : Reg} (hrd : r ≠ d) (v : Word w) :
    ProbTriple tapeSpec uniformImpl C (fun s _ => s.regs r = v) (Stmt.rand d)
      (fun s _ => s.regs r = v) 1 0 0 :=
  ProbTriple.rand fun s hs _ => by rw [regs_setReg_ne _ _ hrd]; exact hs

/-- **`retry_then_sample`**: a retrying caller consumes an unbounded number of words, the
callee draws once more, and the expected costs add: `4 + 1 = 5` at `w = 1` with unit
costs. -/
theorem retry_then_sample :
    ProbTriple tapeSpec uniformImpl .unit (fun _ _ => True)
      (retryZero 0 ;; Stmt.rand 1 : Stmt TapeOp 1) (fun s _ => s.regs 0 = 0) 5 0 0 := by
  have h := (retryZero_spec (w := 1) .unit 0).seq
    (rand_keep .unit (r := 0) (d := 1) (by decide) 0)
  refine h.conseq (fun _ _ h => h) (fun _ _ h => h) ?_ (by simp) (by simp)
  norm_num [CostModel.unit]

/-- **The next sample is uniform after a random-length retry**, without conditioning on
termination: the probability that the draw after `retryZero 0` equals `v` is `1/2` at
`w = 1`. -/
theorem retry_then_sample_uniform (s : State 1) (v : Word 1) :
    wp tapeSpec uniformImpl .unit (retryZero 0 ;; Stmt.rand 1 : Stmt TapeOp 1) s ()
      (fun r _ => ind (r.1.regs 1 = v)) = 2⁻¹ := by
  classical
  rw [wp_seq]
  have hin : ∀ (r₁ : Outcome 1) (σ₁ : Unit),
      wp tapeSpec uniformImpl .unit (Stmt.rand 1) r₁.1 σ₁
        (fun r₂ _ => ind ((seqOut r₁ r₂).1.regs 1 = v)) = 2⁻¹ := by
    intro r₁ σ₁
    cases σ₁
    rw [wp_rand]
    simp only [seqOut, regs_setReg_self]
    rw [Finset.sum_eq_single v (fun u _ hu => by simp [ind, hu]) (by simp)]
    simp [ind]
  simp_rw [hin]
  rw [show (fun (_ : Outcome 1) (_ : Unit) => (2⁻¹ : ℝ≥0∞)) = fun _ _ => 2⁻¹ * 1 from by
    simp, wp_const_mul, retryZero_almostSure, mul_one]

end Caliper
