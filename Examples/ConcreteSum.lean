import Caliper.ConcreteProgram
import Caliper.Examples

/-!
# A program claim with runtime, memory and concreteness

The program is `SumBuf.code 0`, which sums buffer 0 into register 0. Its runtime and memory
bounds are proved as two separate theorems about the same constant `prog`. The verifier's
specification `sumSpec` fixes the cost model, tape, inputs, precondition and postcondition once
and selects both bounds. `concrete_program prog` writes `prog`'s tree out once as `prog.witness`;
the claim commits to it, so `#check_claim` returns a DAG that decodes to `prog`, and the two
bounds recombine into one triple (`Spec.Holds.triple`).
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

/-- info: `Caliper.Examples.ConcreteSum.prog` is written out as `Caliper.Examples.ConcreteSum.prog.witness`, digest 27660242926275007846916638764669850958472641459400510896208859340834294481927 -/
#guard_msgs in
concrete_program prog

/-- The claim, as a predicate on the digest. -/
def SumClaim : ℕ → Prop := ClaimSpec sumSpec

/-- The witness is `prog`'s tree, written out as `prog.witness`. -/
theorem sumClaim :
    SumClaim 27660242926275007846916638764669850958472641459400510896208859340834294481927 :=
  ⟨prog.witness,
    ⟨prog, prog.witness_eq, fun i => ⟨fun _ h => by cases h; exact time i.1 i.2,
      fun _ h => by cases h; exact space i.1 i.2⟩⟩,
    prog.witness.concrete⟩

/-- info: accepted: `Caliper.Examples.ConcreteSum.sumClaim` commits to 27660242926275007846916638764669850958472641459400510896208859340834294481927 -/
#guard_msgs (substring := true) in
#check_claim sumClaim : SumClaim

/-- The claim's tree, read back by `#check_claim` and decoded, is `p`. -/
def readsBack (claimThm claim : Lean.Name) (p : Stmt 64) : Lean.MetaM Unit := do
  let (_, .tree g) ← Concrete.Check.check claimThm (Lean.mkConst claim)
    | throwError "not a tree"
  unless (← (Stmt.ofDagNamed? 64 g).run' {}) == some p do throwError "decodes to another program"

run_meta readsBack ``sumClaim ``SumClaim prog

/-- A consumer of the claim gets a program with both bounds, and one triple for it. -/
example {D : ℕ} (h : SumClaim D) : ∃ c : Stmt 64, ConcreteTree c.tree D ∧ ∀ i,
    Triple sumSpec.C sumSpec.tape (sumSpec.Pre i) c
      (fun s => sumSpec.Post i s ∧ sumSpec.Post i s) (6 * i.1.size + 5) 0 0 := by
  obtain ⟨t, ⟨c, rfl, hc⟩, hd⟩ := h
  exact ⟨c, hd, hc.triple rfl rfl⟩

/-! ## Imports, size and sharing -/

/-- Claims only that the program is written out. -/
def AnyProgram : ℕ → Prop := ClaimProgram (w := 64) fun _ => True

/-- A claim for the named program `p`. -/
macro "any_claim " p:ident : term =>
  `(⟨$(Lean.mkIdent (p.getId ++ `witness)), ⟨$p, $(Lean.mkIdent (p.getId ++ `witness_eq)), trivial⟩,
    $(Lean.mkIdent (p.getId ++ `witness ++ `concrete))⟩)

/-- `n` moves, then `skip`, nested to the right: a tree of depth `n`. -/
def line : ℕ → Stmt 64
  | 0 => .skip
  | n + 1 => .seq (.mov 0 1) (line n)

/-- A thousand instructions. -/
def thousand : Stmt 64 := line 1000

/-- info: `Caliper.Examples.ConcreteSum.thousand` is written out as `Caliper.Examples.ConcreteSum.thousand.witness`, digest 34072996403697460629434382900460948166647304397771571235328328965674644707274 -/
#guard_msgs in
concrete_program thousand

/-- `prog` and `thousand`, each twice, around a move. Naming it reads neither again: they are
references in its tree, and the kernel does not unfold them. -/
def importer : Stmt 64 := .seq thousand (.seq prog (.seq (.mov 3 4) (.seq prog thousand)))

/-- info: `Caliper.Examples.ConcreteSum.importer` is written out as `Caliper.Examples.ConcreteSum.importer.witness`, digest 107121619821525636278675429082581073737704130627757377093755612694220353484397 -/
#guard_msgs in
concrete_program importer

theorem importerClaim :
    AnyProgram 107121619821525636278675429082581073737704130627757377093755612694220353484397 :=
  any_claim importer

/-- info: accepted: `Caliper.Examples.ConcreteSum.importerClaim` commits to 107121619821525636278675429082581073737704130627757377093755612694220353484397 -/
#guard_msgs (substring := true) in
#check_claim importerClaim : AnyProgram

-- Read back, with each named program decoded once.
run_meta readsBack ``importerClaim ``AnyProgram importer

-- References do not change the commitment: the digest is that of the tree written out in full.
#guard importer.tree.digest = 107121619821525636278675429082581073737704130627757377093755612694220353484397

/-- A program that inspects a named program instead of placing it cannot be named. -/
def inspects : Stmt 64 := match thousand with | .seq a _ => a | _ => .skip

/-- error: the kernel could not check the tree of `Caliper.Examples.ConcreteSum.inspects`. A program it mentions by name ([Caliper.Examples.ConcreteSum.thousand]) may be inspected rather than placed in `Caliper.Examples.ConcreteSum.inspects`; inline that program. -/
#guard_msgs in
concrete_program inspects

/-- A tree constant that is not a registered witness is not accepted as one, although the claim
is true. -/
noncomputable def unregistered : Tree := thousand.witness

theorem unregisteredClaim :
    AnyProgram 34072996403697460629434382900460948166647304397771571235328328965674644707274 :=
  ⟨unregistered, ⟨thousand, thousand.witness_eq, trivial⟩, thousand.witness.concrete⟩

/-- error: `Caliper.Examples.ConcreteSum.unregisteredClaim`: `Caliper.Examples.ConcreteSum.unregistered` is not a named witness -/
#guard_msgs in
#check_claim unregisteredClaim : AnyProgram

/-- `p ;; p`, `n` times over: `n + 1` distinct statements, `2 ^ n` moves written out. -/
def doubling : ℕ → Stmt 64
  | 0 => .mov 0 1
  | n + 1 => let p := doubling n; .seq p p

/-- A million moves, built with sharing and not named in parts: the encoder visits each object
once, and the kernel checks the tree without expanding it. -/
def million : Stmt 64 := doubling 20

/-- info: `Caliper.Examples.ConcreteSum.million` is written out as `Caliper.Examples.ConcreteSum.million.witness`, digest 62071572002328010715027603654270998624019321242179446338587555139774397867031 -/
#guard_msgs in
concrete_program million

theorem millionClaim :
    AnyProgram 62071572002328010715027603654270998624019321242179446338587555139774397867031 :=
  any_claim million

/-! The DAG has 24 nodes (21 statements, 3 numbers) and decodes to a statement whose two halves
are one object at every level. -/
run_meta do
  let (_, .tree g) ← Concrete.Check.check ``millionClaim (Lean.mkConst ``AnyProgram) | throwError "not a tree"
  let some q ← (Stmt.ofDagNamed? 64 g).run' {} | throwError "not decoded"
  let rec shared : Stmt 64 → ℕ → Bool
    | .seq a b, n + 1 => Witness.addr a == Witness.addr b && shared a n
    | a, 0 => a == .mov 0 1
    | _, _ => false
  unless shared q 20 do throwError "decodes to another program, or without sharing"


/-! ## Building a program in steps

A generator commits a program piece by piece with `defineProgram`: chunks first, then pairs of
earlier pieces, each mentioning its parts by name. No step reads an earlier piece again or holds
the whole program, so the cost is linear in the program and the memory in use does not grow with
it (outside the test suite: 64 and 256 chunks both take about 134 ms per chunk, mostly the
kernel's hashing, at the same peak memory). -/

/-- Eight instructions for chunk `i`. -/
def block (i : ℕ) : Stmt 64 :=
  .imm 0 (BitVec.ofNat 64 i) ;; .imm 1 (BitVec.ofNat 64 (i + 1)) ;; .bin .add 2 0 1 ;;
  .bin .mul 3 2 2 ;; .imm 4 (BitVec.ofNat 64 (3 * i)) ;; .bin .xor 5 3 4 ;; .mov 6 5 ;;
  .un .not 7 6

open Lean Meta in
/-- Commit `block 0`, …, `block (n - 1)` under `pre`, then pair them up level by level (`n` a
power of two). Returns the root. -/
def generate (pre : Name) (n : ℕ) : MetaM Name := do
  let mut layer : Array Name := #[]
  for i in [0:n] do
    let c := pre ++ Name.mkSimple s!"chunk{i}"
    discard <| defineProgram c (mkApp (mkConst ``block) (mkNatLit i))
    layer := layer.push c
  let mut j := 0
  while layer.size > 1 do
    let mut next := #[]
    for k in [0:layer.size / 2] do
      let c := pre ++ Name.mkSimple s!"node{j}"
      j := j + 1
      discard <| defineProgram c <| mkApp3 (mkConst ``Stmt.seq) (mkNatLit 64)
        (mkConst layer[2 * k]!) (mkConst layer[2 * k + 1]!)
      next := next.push c
    layer := next
  return layer[0]!

run_meta discard <| generate `Caliper.Examples.ConcreteSum.gen 16

/-- The same program in one piece, for comparison. -/
def whole : ℕ → ℕ → Stmt 64
  | i, 0 => block i
  | i, k + 1 => .seq (whole i k) (whole (i + 2 ^ k) k)

theorem genClaim :
    AnyProgram 92988932376077661571550177821622890458540434859727565700481193572225645970811 :=
  any_claim gen.node14

/-- info: accepted: `Caliper.Examples.ConcreteSum.genClaim` commits to 92988932376077661571550177821622890458540434859727565700481193572225645970811 -/
#guard_msgs (substring := true) in
#check_claim genClaim : AnyProgram

-- The pieces add up to the program written in one piece, with the same commitment.
run_meta readsBack ``genClaim ``AnyProgram (whole 0 4)
#guard (whole 0 4).tree.digest =
  92988932376077661571550177821622890458540434859727565700481193572225645970811

end Caliper.Examples.ConcreteSum
