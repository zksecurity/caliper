import Caliper.Retry

/-!
# Composing randomized subroutines

A retrying caller makes an unbounded number of calls to the tape oracle. A callee then draws
once more. Its draw remains uniform, and expected costs add. The sampler is stateless
(`uniformImpl`), so there is no cursor to hand from caller to callee.
-/

open Caliper
open scoped ENNReal

namespace CaliperExamples.Composition

/-- Expected costs add: retry (`4`) then one draw (`1`). -/
example :
    ProbTriple tapeSpec uniformImpl .unit (fun _ _ => True)
      (retryZero 0 ;; Stmt.rand 1 : Stmt TapeOp 1) (fun s _ => s.regs 0 = 0) 5 0 0 :=
  retry_then_sample

/-- The next sample is uniform after a random-length retry, without conditioning on
termination. The caller's almost-sure termination is proved separately
(`retryZero_almostSure`). -/
example (s : State 1) (v : Word 1) :
    wp tapeSpec uniformImpl .unit (retryZero 0 ;; Stmt.rand 1 : Stmt TapeOp 1) s ()
      (fun r _ => ind (r.1.regs 1 = v)) = 2⁻¹ :=
  retry_then_sample_uniform s v

/-- Deterministic callees are specified once, by a query-free `Triple`, and run unchanged
after a randomized caller. -/
example {c : Stmt TapeOp 1} {Q : State 1 → Prop} {T : ℕ} {D M : ℤ}
    (h : Triple tapeSpec .unit (fun s => s.regs 0 = 0) c Q T D M) :
    ProbTriple tapeSpec uniformImpl .unit (fun _ _ => True) (retryZero 0 ;; c)
      (fun s _ => Q s) (4 + T) D (max 0 M) := by
  have hc := (ProbTriple.of_triple (I := uniformImpl) h (fun _ => True)).conseq
    (P' := fun s _ => s.regs 0 = 0) (Q' := fun s _ => Q s)
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) le_rfl le_rfl le_rfl
  have hseq := (retryZero_spec (w := 1) .unit 0).seq hc
  norm_num [CostModel.unit] at hseq
  exact hseq

/-- Elapsed time is external accounting: even radically different costs preserve the
transcript, all state changes and memory usage. -/
example {S : OSpec TapeOp} {C C' : CostModel} {c : Stmt TapeOp 64} {s s' : State 64}
    {τ : Transcript TapeOp 64} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) :
    ∃ t', Exec S C' c s τ s' t' d p := h.withCostModel C'

/-- This tape fails twice, succeeds, and supplies a fresh word to the callee. -/
example : (run tapeSpec .unit (tapeD fun i => if i = 2 then (0 : Word 1) else 1) 20
    (retryZero 0 ;; Stmt.rand 1 : Stmt TapeOp 1) (State.init 1) 0).map
    (fun (s, pos, _, t, _, _) => (s.regs 0, s.regs 1, pos, t)) = some (0, 1, 4, 7) := by
  decide

end CaliperExamples.Composition
