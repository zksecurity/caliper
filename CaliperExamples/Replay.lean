import Caliper.Tape
import Caliper.Builder
import Caliper.Render
import Caliper.Liveness

/-!
# Replaying computations against fixed word tapes

These examples are compiled by `lake build CaliperExamples`, including in CI. A tape draw is
a call to the tape oracle (`Stmt.rand`), and a fixed tape is the deterministic
implementation `tapeD tape`, whose hidden state is the cursor: `run tapeSpec C
(tapeD tape) fuel c s pos` runs `c` from cursor `pos` and returns the final cursor next
to the final machine state, together with the transcript of draws. The tape is supplied
by the caller; the same tape, initial state and cursor always give the same run.
-/

namespace CaliperExamples.Replay

open Caliper

def tape : RandomTape 64 := fun i => BitVec.ofNat 64 (i + 7)

def pair : Stmt TapeOp 64 := .rand 0 ;; .rand 1

/-- Two draws: the words under cursors 0 and 1, the cursor advanced to 2, time 2. -/
example : (run tapeSpec .unit (tapeD tape) 10 pair (State.init 64) 0).map
    (fun (s, pos, _, t, d, p) => (s.regs 0, s.regs 1, pos, t, d, p)) =
    some (7, 8, 2, 2, 0, 0) := rfl

/-- The transcript records each draw: the tape oracle, no arguments, one answer word. -/
example : (run tapeSpec .unit (tapeD tape) 10 pair (State.init 64) 0).map
    (fun (_, _, τ, _) => τ) = some [⟨.rand, [], [7]⟩, ⟨.rand, [], [8]⟩] := rfl

/-- A resumed execution continues from the returned cursor. -/
example : (do
    let (s, pos, _, _) ← run tapeSpec .unit (tapeD tape) 10 pair (State.init 64) 0
    let (s', pos', _, t, d, p) ← run tapeSpec .unit (tapeD tape) 10 (.rand 2) s pos
    pure (s'.regs 2, pos', t, d, p)) = some (9, 3, 1, 0, 0) := rfl

/-- Starting from cursor 5 reads the word under it. -/
example : (run tapeSpec .unit (tapeD tape) 10 (.rand 0) (State.init 64) 5).map
    (fun (s, pos, _) => (s.regs 0, pos)) = some (12, 6) := rfl

example : (run tapeSpec .unit (tapeD RandomTape.zero) 10 pair (State.init 64) 0).map
    (fun (s, pos, _, t, _, _) => (s.regs 0, s.regs 1, pos, t)) = some (0, 0, 2, 2) := rfl

/-- Only the branch actually taken consumes words. -/
def branch : Stmt TapeOp 4 :=
  .rand 0 ;; .ifNZ 0 (.rand 1 ;; .rand 2) .skip ;; .rand 3

example : (run tapeSpec .unit (tapeD fun i => BitVec.ofNat 4 i) 20 branch (State.init 4) 0).map
    (fun (s, pos, _, t, _, _) => (s.regs 3, pos, t)) = some (1, 2, 3) := rfl

example :
    (run tapeSpec .unit (tapeD fun i => BitVec.ofNat 4 (i + 1)) 20 branch (State.init 4) 0).map
    (fun (s, pos, _, t, _, _) => (s.regs 3, pos, t)) = some (4, 4, 5) := rfl

/-- Even the zero-bit word consumes one tape position. -/
example : (run tapeSpec .unit (tapeD RandomTape.zero) 2 (.rand 0) (State.init 0) 0).map
    (fun (s, pos, _, t, _, _) => (s.regs 0, pos, t)) = some (0, 1, 1) := rfl

/-- A replayed run is an execution, and its transcript replays to the final cursor
(`run_sound`): the bridge from these pins to the program logic. -/
example : Exec tapeSpec .unit pair (State.init 64) [⟨.rand, [], [7]⟩, ⟨.rand, [], [8]⟩]
      (((State.init 64).setReg 0 7).setReg 1 8) 2 0 0 ∧
    (tapeD tape).replay 0 [⟨.rand, [], [7]⟩, ⟨.rand, [], [8]⟩] = some 2 :=
  run_sound 10 (c := pair) rfl

example : Build.build (Build.rand (ι := TapeOp) (w := 64)) = (0, .rand 0) := rfl
example : (Stmt.rand (ι := TapeOp) (w := 64) 0).renderString = "r0 ← rand()" := rfl
example : pair.staticTime? .unit = some 2 := rfl
example : pair.readsSet = ∅ := by decide
example : pair.writesSet = {0, 1} := by decide
example : (Stmt.rand (ι := TapeOp) (w := 64) 0).QueryFree = False := rfl
example : pair.WellArity tapeSpec := by decide

end CaliperExamples.Replay
