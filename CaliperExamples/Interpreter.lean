import Caliper.Tape
import Caliper.WP

/-!
# The interpreter against stateful oracles

`run S C H fuel c s st` executes `c` against a deterministic implementation `H` started in
hidden state `st`, and returns the final machine and hidden states, the transcript, and the
time and memory. These pins are checked by `decide`, i.e. by evaluating the interpreter in
the kernel. They show a stateful counter oracle, a two-argument oracle that logs its calls,
the arity discipline (every ill-shaped call faults), oracle aborts, two implementations
side by side (`DImpl.sum`), and the replay certificate turning a run into a point
evaluation of `wp` (`wpT_of_run`).
-/

open Caliper
open scoped ENNReal

namespace CaliperExamples.Interpreter

/-- One oracle, the counter: no arguments, one answer word, the call count. -/
def ctrSpec : OSpec Unit := ⟨fun _ => 0, fun _ => 1⟩

/-- A counter oracle: answers its hidden call count and increments it. -/
def ctrD (w : ℕ) : DImpl Unit ℕ w := fun _ _ n => some ([BitVec.ofNat w n], n + 1)

/-- Two counter calls, then their sum: `r0 ← ctr(); r1 ← ctr(); r2 ← r0 + r1`. -/
def ctrProg : Stmt Unit 8 :=
  .seq (.query () [0] []) (.seq (.query () [1] []) (.bin .add 2 0 1))

/-- Starting the counter at 5: registers 5, 6 and 11; the counter ends at 7; time is two
unit-price calls plus one add. -/
example : (run ctrSpec .unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
    (fun r => ((r.1.regs 0).toNat, (r.1.regs 1).toNat, (r.1.regs 2).toNat, r.2.1,
      r.2.2.2.1)) =
      some (5, 6, 11, 7, 3) := by
  decide

/-- The run is memory-neutral: net and peak change `0`. -/
example : (run ctrSpec .unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
    (fun r => r.2.2.2.2) = some (0, 0) := by
  decide

/-- The recorded transcript of the same run. -/
example : (run ctrSpec .unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
    (fun r => r.2.2.1) = some [⟨(), [], [5]⟩, ⟨(), [], [6]⟩] := by
  decide

/-- A call costs one unit in every cost model: with an add priced at 5, the run costs
`1 + 1 + 5`. -/
example : (run ctrSpec { CostModel.unit with bin := fun _ => 5 } (ctrD 8) 10
    ctrProg (State.init 8) 0).map (fun r => r.2.2.2.1) = some 7 := by
  decide

/-- Arity is checked like `Exec`: a call with one argument register to a 0-argument oracle
faults. -/
example : run ctrSpec .unit (ctrD 8) 10 (.query () [0] [3] : Stmt Unit 8)
    (State.init 8) 0 = none := by decide

/-- A call with the wrong number of destinations faults. -/
example : run ctrSpec .unit (ctrD 8) 10 (.query () [0, 1] [] : Stmt Unit 8)
    (State.init 8) 0 = none := by decide

/-- A repeated destination faults, even when the lengths match (here a two-word oracle). -/
example : run ⟨fun _ => 0, fun _ => 2⟩ .unit
    (fun _ _ n => some ([BitVec.ofNat 8 n, 0], n + 1) : DImpl Unit ℕ 8) 10
    (.query () [0, 0] [] : Stmt Unit 8) (State.init 8) 0 = none := by decide

/-- An answer of the wrong length faults: no silent truncation, no stale register. -/
example : run ctrSpec .unit
    (fun _ _ n => some ([0, 0], n) : DImpl Unit ℕ 8) 10
    (.query () [0] [] : Stmt Unit 8) (State.init 8) 0 = none := by decide

/-- An oracle abort is a fault. -/
example : run ctrSpec .unit (fun _ _ _ => none : DImpl Unit ℕ 8) 10
    (.query () [0] [] : Stmt Unit 8) (State.init 8) 0 = none := by decide

/-- A two-argument oracle (a toy compression function `h(x, y) = x * y + 1`) that keeps a call
log in its hidden state. -/
def mulD : DImpl Unit (List (List (Word 8))) 8 := fun _ x log =>
  match x with
  | [a, b] => some ([a * b + 1], log ++ [x])
  | _ => none

/-- `r2 ← h(r0, r1)` with `r0 = 3`, `r1 = 4`: answer 13, the log records the arguments. -/
example : (run ⟨fun _ => 2, fun _ => 1⟩ .unit mulD 10
    (.seq (.imm 0 3) (.seq (.imm 1 4) (.query () [2] [0, 1])) : Stmt Unit 8)
    (State.init 8) []).map (fun r => (r.1.regs 2, r.2.1)) = some (13, [[3, 4]]) := by
  decide

/-- Two oracles side by side (`DImpl.sum`): a tape call moves only the tape cursor, a
counter call only the counter. -/
example : (run (tapeSpec.sum ctrSpec) .unit
    ((tapeD fun _ => (1 : Word 1)).sum (ctrD 1)) 10
    (.seq (.query (.inl .rand) [0] []) (.seq (.query (.inr ()) [1] [])
      (.query (.inl .rand) [2] [])) : Stmt (TapeOp ⊕ Unit) 1)
    (State.init 1) (0, 0)).map (fun r => (r.2.1, r.2.2.1.length)) = some ((2, 1), 3) := by
  decide

/-- **Replay certificate.** Against the counter, the expected final value of `r2` is the
interpreter's answer, 11, with probability one. -/
example : wp ctrSpec (ctrD 8).toImpl .unit ctrProg (State.init 8) 5
    (fun r _ => if r.1.regs 2 = 11 then 1 else 0) = 1 := by
  obtain ⟨⟨s', st', τ, t, d, p⟩, hx⟩ :
      ∃ x, run ctrSpec .unit (ctrD 8) 10 ctrProg (State.init 8) 5 = some x := ⟨_, rfl⟩
  have h2 : (run ctrSpec .unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
      (fun r => r.1.regs 2) = some 11 := by decide
  simp only [hx, Option.map_some, Option.some.injEq] at h2
  rw [wp, wpT_of_run hx]
  simp [h2]

end CaliperExamples.Interpreter
