import Caliper.Retry

/-! Probability laws for actual Caliper programs, checked during the CI build. Every law is an
expectation `wp` against the uniform sampler `uniformImpl` (or against any implementation,
for code that calls no oracle), and runtime laws are `runTimePMF`. -/
open Caliper
open scoped ENNReal

namespace CaliperExamples.Distributions

variable {w : ℕ}

/-- A sample is uniform, from every state. -/
example (s : State w) (r : Reg) (v : Word w) :
    wp tapeSpec uniformImpl .unit (Stmt.rand r) s () (fun o _ => ind (o.1.regs r = v)) =
      ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [wp_rand]
  simp only [regs_setReg_self]
  rw [Finset.sum_eq_single v (fun u _ hu => by rw [ind_false hu, mul_zero]) (by simp),
    ind_true rfl, mul_one]

/-- Two independent output words: every ordered pair has mass `2^(-2w)`. -/
example (x y : Word w) :
    wp tapeSpec uniformImpl .unit (Stmt.rand 0 ;; Stmt.rand 1) (State.init w) ()
      (fun o _ => ind (o.1.regs 0 = x ∧ o.1.regs 1 = y)) = (((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) ^ 2 := by
  classical
  rw [wp_seq, wp_rand]
  simp_rw [wp_rand, seqOut, regs_setReg_self, regs_setReg_ne _ _ (show (0 : Reg) ≠ 1 by decide)]
  rw [Finset.sum_eq_single x (fun u _ hu => by simp [ind_false (fun h : u = x ∧ _ => hu h.1)])
    (by simp)]
  rw [Finset.sum_eq_single y (fun u _ hu => by simp [ind_false hu])
    (by simp)]
  rw [ind_true ⟨rfl, rfl⟩, mul_one, sq]

/-- Random output need not imply random runtime. -/
example (s : State w) :
    runTimePMF tapeSpec uniformImpl .unit (Stmt.rand 0) s () = PMF.pure 1 := by
  apply runTimePMF_eq_pure
  rw [wp_rand]
  simp only [ind_true, mul_one]
  exact Word.sum_uniform

example (s : State w) :
    (runTimePMF tapeSpec uniformImpl .unit (Stmt.rand 0) s ()).expect ENat.toENNReal = 1 := by
  have h : runTimePMF tapeSpec uniformImpl .unit (Stmt.rand 0) s () = PMF.pure 1 := by
    apply runTimePMF_eq_pure
    rw [wp_rand]
    simp only [ind_true, mul_one]
    exact Word.sum_uniform
  rw [h, PMF.expect_pure]
  rfl

/-- An invalid load is charged to infinity, even though it fails immediately, against every
implementation of every interface. -/
example {ι σ : Type} (S : OSpec ι) (I : Impl ι σ 64) (st : σ) :
    runTimePMF S I .unit (.memLoad 0 0 0) (State.init 64) st = PMF.pure ⊤ := by
  apply runTimePMF_eq_pure_top
  refine wpT_eq_zero_of_not_exec (fun τ s' t d p he => ?_) _
  cases he with
  | memLoad h => simp [State.init] at h

/-- A deterministic program has a point-mass runtime, against every implementation. -/
example {ι σ : Type} (S : OSpec ι) (I : Impl ι σ 64) (st : σ) :
    runTimePMF S I .unit (.imm 0 (7 : Word 64)) (State.init 64) st = PMF.pure 1 :=
  runTimePMF_of_exec_nil Exec.imm

/-- A sampled one triggers an invalid load; a sampled zero returns safely. -/
def maybeFault : Stmt TapeOp 1 := Stmt.rand 0 ;; .ifNZ 0 (.memLoad 1 0 0) .skip

example : runTimePMF tapeSpec uniformImpl .unit maybeFault (State.init 1) () ⊤ =
    (2 : ℝ≥0∞)⁻¹ := by
  classical
  rw [runTimePMF_top, maybeFault, wp_seq, wp_rand]
  have hbody : ∀ v : Word 1, wp tapeSpec uniformImpl .unit (.ifNZ 0 (.memLoad 1 0 0) .skip)
      ((State.init 1).setReg 0 v) () (fun _ _ => 1) = if v = 0 then 1 else 0 := by
    intro v
    split_ifs with hv
    · rw [wp_ifNZ_false (by simpa using hv), wp_of_exec_nil (r := (_, 0, 0, 0)) .skip]
    · rw [wp_ifNZ_true (by simpa using hv)]
      refine wpT_eq_zero_of_not_exec (fun τ s' t d p he => ?_) _
      cases he with
      | memLoad h => simp [State.init, State.setReg] at h
  simp only [hbody]
  rw [sum_uniform_ite_zero]
  norm_num

end CaliperExamples.Distributions
