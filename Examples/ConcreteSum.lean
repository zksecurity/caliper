import Caliper.ConcreteProgram
import Caliper.Examples

/-!
# A program claim with runtime, memory and concreteness

The program is `SumBuf.code 0`, which sums buffer 0 into register 0. Its runtime and memory
bounds are proved as two separate theorems about the same constant `prog`. The claim commits to
`prog`'s tree and states both bounds of that program, so `#check_claim` returns a tree that
decodes to a program with both bounds, and the bounds recombine into one triple
(`TimeTriple.and_space`, which uses that the machine is deterministic).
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

/-- Memory alone: no allocation. -/
theorem space (arr : Array (Word 64)) (h : arr.size < 2 ^ 64) :
    SpaceTriple .unit RandomTape.zero (fun s => s.bufs 0 = arr) prog
      (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) 0 0 :=
  (SumBuf.spec_unit 0 arr h).space

/-- What the claim says about the program: both bounds, for every input buffer. -/
def Bounds (c : Stmt 64) : Prop :=
  ∀ arr : Array (Word 64), arr.size < 2 ^ 64 →
    TimeTriple .unit RandomTape.zero (fun s => s.bufs 0 = arr) c
        (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) (6 * arr.size + 5) ∧
      SpaceTriple .unit RandomTape.zero (fun s => s.bufs 0 = arr) c
        (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) 0 0

/-- The claim, as a predicate on the digest. -/
def SumClaim : ℕ → Prop := ClaimProgram Bounds

/-- The witness is `prog`'s tree, written out; the kernel checks that it is `prog.tree`. -/
theorem sumClaim :
    SumClaim 27660242926275007846916638764669850958472641459400510896208859340834294481927 :=
  ⟨witness% prog.tree, ⟨prog, rfl, fun arr h => ⟨time arr h, space arr h⟩⟩, by concrete_tree⟩

/-- info: accepted: `Caliper.Examples.ConcreteSum.sumClaim` commits to 27660242926275007846916638764669850958472641459400510896208859340834294481927 -/
#guard_msgs (substring := true) in
#check_claim sumClaim : SumClaim

instance : Inhabited Tree := ⟨.leaf []⟩

/-- The tree with all sharing expanded. Exponential in general; fine for this small program. -/
partial def expand (g : Witness.Dag) (i : ℕ) : Tree :=
  match g.nodes[i]! with
  | .leaf bs => .leaf bs
  | .node cs => .node (cs.toList.map (expand g))

-- The tree `#check_claim` reads from the proof decodes to `prog`.
run_meta do
  let claim := Lean.mkConst ``SumClaim
  let (_, .tree g) ← Concrete.Check.check ``sumClaim claim | throwError "not a tree"
  unless Stmt.ofTree? 64 (expand g g.root) == some prog do throwError "decodes to another program"

/-- A consumer of the claim gets a program with both bounds, and one triple for it. -/
example {D : ℕ} (h : SumClaim D) : ∃ c : Stmt 64, ConcreteTree c.tree D ∧
    ∀ arr : Array (Word 64), arr.size < 2 ^ 64 →
      Triple .unit RandomTape.zero (fun s => s.bufs 0 = arr) c
        (fun s => s.regs 0 = SumBuf.sumTo arr arr.size ∧ s.regs 0 = SumBuf.sumTo arr arr.size) (6 * arr.size + 5) 0 0 := by
  obtain ⟨t, ⟨c, rfl, hc⟩, hd⟩ := h
  exact ⟨c, hd, fun arr h => (hc arr h).1.and_space (hc arr h).2⟩

end Caliper.Examples.ConcreteSum
