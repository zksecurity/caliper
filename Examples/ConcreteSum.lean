import Caliper.ConcreteProgram
import Caliper.Examples

/-!
# A program claim with runtime, memory and concreteness

The program is `SumBuf.code 0`, which sums buffer 0 into register 0. Its runtime and memory
bounds are proved as two separate theorems about the same constant `prog`. The verifier's
specification `sumSpec` fixes the cost model, tape, inputs, precondition and postcondition once
and selects both bounds. The claim commits to `prog`'s tree, so `#check_claim` returns a DAG that
decodes to `prog`, and the two bounds recombine into one triple (`Spec.Holds.triple`).
-/

namespace Caliper.Examples.ConcreteSum

open Caliper Concrete

/-- The program. -/
abbrev prog : Stmt 64 := SumBuf.code 0

/-- Runtime alone: `6n + 5` steps on a buffer of `n` words. -/
theorem time (arr : Array (Word 64)) (h : arr.size < 2 ^ 64) :
    TimeTriple .unit RandomTape.zero (fun s => s.bufs 0 = arr) prog
      (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) (6 * arr.size + 5) :=
  (SumBuf.spec_unit 0 arr h).time

/-- Memory alone: no buffer growth, net or peak, relative to the initial state. -/
theorem space (arr : Array (Word 64)) (h : arr.size < 2 ^ 64) :
    SpaceTriple .unit RandomTape.zero (fun s => s.bufs 0 = arr) prog
      (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) 0 0 :=
  (SumBuf.spec_unit 0 arr h).space

/-- The verifier's specification: sum a buffer of fewer than `2 ^ 64` words, in `6n + 5` steps,
with no buffer growth. -/
def sumSpec : Spec 64 where
  C := .unit
  tape := RandomTape.zero
  Input := {arr : Array (Word 64) // arr.size < 2 ^ 64}
  Pre i s := s.bufs 0 = i.1
  Post i s := s.regs 0 = SumBuf.sumTo i.1 i.1.size
  time := some fun i => 6 * i.1.size + 5
  space := some fun _ => (0, 0)

/-- The claim, as a predicate on the digest. -/
def SumClaim : ℕ → Prop := ClaimSpec sumSpec

/-- The witness is `prog`'s tree, written out; the kernel checks that it is `prog.tree`. -/
theorem sumClaim :
    SumClaim 27660242926275007846916638764669850958472641459400510896208859340834294481927 :=
  ⟨witness% prog.tree,
    ⟨prog, by tree_rfl, fun i => ⟨fun _ h => by cases h; exact time i.1 i.2,
      fun _ h => by cases h; exact space i.1 i.2⟩⟩,
    by concrete_tree⟩

/-- info: accepted: `Caliper.Examples.ConcreteSum.sumClaim` commits to 27660242926275007846916638764669850958472641459400510896208859340834294481927 -/
#guard_msgs (substring := true) in
#check_claim sumClaim : SumClaim

-- The DAG `#check_claim` reads from the proof decodes to `prog`.
run_meta do
  let (_, .tree g) ← Concrete.Check.check ``sumClaim (Lean.mkConst ``SumClaim)
    | throwError "not a tree"
  unless Stmt.ofDag? 64 g == some prog do throwError "decodes to another program"

/-- A consumer of the claim gets a program with both bounds, and one triple for it. -/
example {D : ℕ} (h : SumClaim D) : ∃ c : Stmt 64, ConcreteTree c.tree D ∧ ∀ i,
    Triple sumSpec.C sumSpec.tape (sumSpec.Pre i) c
      (fun s => sumSpec.Post i s ∧ sumSpec.Post i s) (6 * i.1.size + 5) 0 0 := by
  obtain ⟨t, ⟨c, rfl, hc⟩, hd⟩ := h
  exact ⟨c, hd, hc.triple rfl rfl⟩

/-! ## Size and sharing -/

/-- `n` moves, then `skip`, nested to the right: a tree of depth `n`. -/
def line : ℕ → Stmt 64
  | 0 => .skip
  | n + 1 => .seq (.mov 0 1) (line n)

/-- Claims only that the program is written out. -/
def AnyProgram : ℕ → Prop := ClaimProgram (w := 64) fun _ => True

/-- A thousand instructions. The elaborator's `rfl` gives up at this depth; `tree_rfl` does
not. -/
theorem thousand :
    AnyProgram 34072996403697460629434382900460948166647304397771571235328328965674644707274 :=
  ⟨witness% (line 1000).tree, ⟨line 1000, by tree_rfl, trivial⟩, by concrete_tree⟩

/-- info: accepted: `Caliper.Examples.ConcreteSum.thousand` commits to 34072996403697460629434382900460948166647304397771571235328328965674644707274 -/
#guard_msgs (substring := true) in
#check_claim thousand : AnyProgram

/-- `p ;; p`, `n` times over: `n + 1` distinct statements, `2 ^ n` moves written out. -/
def doubling : ℕ → Stmt 64
  | 0 => .mov 0 1
  | n + 1 => let p := doubling n; .seq p p

/-! Decoding a DAG takes one step per distinct node and keeps the sharing: `doubling 16` is
20 distinct nodes (17 statements, 3 numbers) and decodes to a statement whose two halves are
one object at every level. (`Stmt.tree` itself expands sharing, so the encoding of `doubling n`
is built in time `2 ^ n`; 16 keeps that small.) -/
run_meta do
  let .ok g := Witness.readDag (Witness.toWitness (doubling 16).tree) | throwError "not read"
  unless g.nodes.size == 20 do throwError "{g.nodes.size} nodes"
  let some q := Stmt.ofDag? 64 g | throwError "not decoded"
  let rec shared : Stmt 64 → ℕ → Bool
    | .seq a b, n + 1 => Witness.addr a == Witness.addr b && shared a n
    | a, 0 => a == .mov 0 1
    | _, _ => false
  unless shared q 16 do throwError "decodes to another program, or without sharing"

end Caliper.Examples.ConcreteSum
