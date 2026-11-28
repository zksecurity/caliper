import Caliper.Retry

/-!
# A randomized loop with no fixed runtime bound

With one-bit words, retrying until zero takes two attempts on average. Each attempt costs
one call and one branch, giving expected unit cost four. Against the uniform sampler the
runtime law is geometric and has no atom at `⊤`; on a fixed tape with no zero the loop
never terminates, and the interpreter replays fixed tapes.
-/
open Caliper
open scoped ENNReal

namespace CaliperExamples.Retry

example (n : ℕ) :
    runTimePMF tapeSpec uniformImpl .unit (retryZero 0) (State.init 1) ()
        ((2 * (n + 1) : ℕ) : ℕ∞) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  have h := retryZero_timePMF .unit 0 (State.init 1) n
  norm_num [CostModel.unit, pow_succ, Nat.mul_comm] at h ⊢
  exact h

example : runTimePMF tapeSpec uniformImpl .unit (retryZero 0) (State.init 1) () ⊤ = 0 :=
  retryZero_timePMF_top _ _ _

example :
    (runTimePMF tapeSpec uniformImpl .unit (retryZero 0) (State.init 1) ()).expect
      ENat.toENNReal = 4 := by
  rw [retryZero_timePMF_expect]
  norm_num [CostModel.unit]

/-- The degenerate zero-bit word always succeeds on the first attempt. -/
example :
    (runTimePMF tapeSpec uniformImpl .unit (retryZero 0) (State.init 0) ()).expect
      ENat.toENNReal = 2 := by
  rw [retryZero_timePMF_expect]
  norm_num [CostModel.unit]

/-- A tape of ones has no zero: the interpreter returns nothing at any fuel. -/
example (f : ℕ) :
    run tapeSpec .unit (tapeD fun _ => (1 : Word 1)) f (retryZero 0) (State.init 1) 0 = none :=
  run_retryZero_no_zero (fun _ => by decide) f _ _

/-- Replay three failures and a success: four attempts, eight cost units, the cursor at 4. -/
example : (run tapeSpec .unit (tapeD fun i => if i < 3 then (1 : Word 1) else 0) 20
    (retryZero 0) (State.init 1) 0).map
    (fun (s, pos, _, t, d, p) => (s.regs 0, pos, t, d, p)) = some (0, 4, 8, 0, 0) := by
  decide

example : (run tapeSpec .unit (tapeD RandomTape.zero) 3 (retryZero 0) (State.init 64) 0).map
    (fun (s, pos, _, t, _, _) => (s.regs 0, pos, t)) = some (0, 1, 2) := by
  decide

end CaliperExamples.Retry
