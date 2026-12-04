import CaliperConcrete.Named
import Caliper.Lift
import Caliper.Examples

/-!
# A runtime claim with time, memory and concreteness

The program is `SumBuf.code 0` over no oracle (`Stmt Empty 64`), which sums buffer 0 into
register 0. Its time and memory bounds are proved as two separate deterministic theorems about
the same constant `prog`. The verifier's specification `sumSpec` fixes the interface (none), the
implementation (`Impl.empty`), the cost model, inputs, precondition and postcondition once and
selects both bounds; the deterministic theorems enter it through `ProbTimeTriple.of_timeTriple`
and `ProbSpaceTriple.of_spaceTriple`. `concrete_program prog` writes `prog`'s tree out once as
`prog.witness`; the claim `ConcreteRuntime sumSpec D` commits to it, so `#check_claim` returns a
DAG that decodes to `prog`, and the two bounds recombine into one `ProbTriple`
(`Spec.Holds.probTriple`).

Then the costs of naming: imports of named programs, sharing, a generator that builds a program
in steps, and the refusals. An oracle program is claimed in `CaliperConcrete/Oracle.lean`.
-/

open scoped ENNReal

namespace CaliperConcrete.Sum

open Caliper Caliper.Examples Concrete

/-- The program. -/
abbrev prog : Stmt Empty 64 := SumBuf.code 0

/-- Runtime alone: `6n + 5` steps on a buffer of `n` words. -/
theorem time (arr : Array (Word 64)) (h : arr.size < 2 ^ 64) :
    TimeTriple OSpec.empty .unit (fun s => s.bufs 0 = arr) prog
      (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) (6 * arr.size + 5) :=
  (SumBuf.spec_unit 0 arr h).time

/-- Memory alone: no buffer growth, net or peak, relative to the initial state. -/
theorem space (arr : Array (Word 64)) (h : arr.size < 2 ^ 64) :
    SpaceTriple OSpec.empty .unit (fun s => s.bufs 0 = arr) prog
      (fun s => s.regs 0 = SumBuf.sumTo arr arr.size) 0 0 :=
  (SumBuf.spec_unit 0 arr h).space

/-- The verifier's specification: sum a buffer of fewer than `2 ^ 64` words, in `6n + 5` steps,
with no buffer growth, calling no oracle. -/
def sumSpec : Spec Empty 64 where
  S := OSpec.empty
  C := .unit
  σ := Unit
  I := Impl.empty
  Input := {arr : Array (Word 64) // arr.size < 2 ^ 64}
  Pre i s _ := s.bufs 0 = i.1
  Post i s _ := s.regs 0 = SumBuf.sumTo i.1 i.1.size
  time := some fun i => ((6 * i.1.size + 5 : ℕ) : ℝ≥0∞)
  space := some fun _ => (0, 0)

/-- `prog` meets `sumSpec`: each half from its own deterministic theorem. -/
theorem holds : sumSpec.Holds prog :=
  Spec.Holds.intro
    (fun _ hT i => by
      cases hT
      exact (ProbTimeTriple.of_timeTriple (time i.1 i.2) fun _ => True).conseq
        (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) le_rfl)
    (fun _ hB i => by
      cases hB
      exact (ProbSpaceTriple.of_spaceTriple (space i.1 i.2) fun _ => True).conseq
        (fun _ _ h => ⟨h, trivial⟩) (fun _ _ h => h.1) le_rfl le_rfl)

/-- info: `CaliperConcrete.Sum.prog` is written out as `CaliperConcrete.Sum.prog.witness`, digest 27660242926275007846916638764669850958472641459400510896208859340834294481927 -/
#guard_msgs in
concrete_program prog

/-- The claim, as a predicate on the digest. -/
def SumClaim : ℕ → Prop := ConcreteRuntime sumSpec

/-- The witness is `prog`'s tree, written out as `prog.witness`. -/
theorem sumClaim :
    SumClaim 27660242926275007846916638764669850958472641459400510896208859340834294481927 :=
  ⟨prog.witness, ⟨prog, prog.witness_eq, holds⟩, prog.witness.concrete⟩

/-- info: accepted: `CaliperConcrete.Sum.sumClaim` commits to 27660242926275007846916638764669850958472641459400510896208859340834294481927 -/
#guard_msgs (substring := true) in
#check_claim sumClaim : SumClaim

/-- The claim's tree, read back by `#check_claim` and decoded, is `p`. -/
def readsBack {ι : Type} [Encodable ι] [DecidableEq ι] (claimThm claim : Lean.Name)
    (p : Stmt ι 64) : Lean.MetaM Unit := do
  let (_, g) ← Concrete.Check.check claimThm (Lean.mkConst claim)
  unless (← (Stmt.ofDagNamed? ι 64 g).run' {}) == some p do throwError "decodes to another program"

run_meta readsBack ``sumClaim ``SumClaim prog

/-- A consumer of the claim gets a program with the committed tree and both bounds, and one
`ProbTriple` for it. -/
example {D : ℕ} (h : SumClaim D) : ∃ c : Stmt Empty 64, ConcreteTree c.tree D ∧ ∀ i,
    ProbTriple sumSpec.S sumSpec.I sumSpec.C (sumSpec.Pre i) c (sumSpec.Post i)
      ((6 * i.1.size + 5 : ℕ) : ℝ≥0∞) 0 0 := by
  obtain ⟨c, hd, hc⟩ := h.program
  exact ⟨c, hd, hc.probTriple (T := fun i : sumSpec.Input => ((6 * i.1.size + 5 : ℕ) : ℝ≥0∞))
    (B := fun _ => (0, 0)) rfl rfl⟩

/-! ## Imports, size and sharing -/

/-- Claims only that the program is written out. -/
def AnyProgram : ℕ → Prop := ConcreteProgram (ι := Empty) (w := 64) fun _ => True

/-- A claim for the named program `p`. -/
macro "any_claim " p:ident : term =>
  `(⟨$(Lean.mkIdent (p.getId ++ `witness)), ⟨$p, $(Lean.mkIdent (p.getId ++ `witness_eq)), trivial⟩,
    $(Lean.mkIdent (p.getId ++ `witness ++ `concrete))⟩)

/-- `n` moves, then `skip`, nested to the right: a tree of depth `n`. -/
def line : ℕ → Stmt Empty 64
  | 0 => .skip
  | n + 1 => .seq (.mov 0 1) (line n)

/-- A thousand instructions. -/
def thousand : Stmt Empty 64 := line 1000

/-- info: `CaliperConcrete.Sum.thousand` is written out as `CaliperConcrete.Sum.thousand.witness`, digest 34072996403697460629434382900460948166647304397771571235328328965674644707274 -/
#guard_msgs in
concrete_program thousand

/-- `prog` and `thousand`, each twice, around a move. Naming it reads neither again: they are
references in its tree, and the kernel does not unfold them. -/
def importer : Stmt Empty 64 := .seq thousand (.seq prog (.seq (.mov 3 4) (.seq prog thousand)))

/-- info: `CaliperConcrete.Sum.importer` is written out as `CaliperConcrete.Sum.importer.witness`, digest 107121619821525636278675429082581073737704130627757377093755612694220353484397 -/
#guard_msgs in
concrete_program importer

theorem importerClaim :
    AnyProgram 107121619821525636278675429082581073737704130627757377093755612694220353484397 :=
  any_claim importer

/-- info: accepted: `CaliperConcrete.Sum.importerClaim` commits to 107121619821525636278675429082581073737704130627757377093755612694220353484397 -/
#guard_msgs (substring := true) in
#check_claim importerClaim : AnyProgram

-- `thousand` and `prog` are references in the tree of `importer`.
run_meta do
  let cs := (← Lean.getConstInfo ``importer.witness).value!.getUsedConstants
  unless cs.contains ``thousand.witness && cs.contains ``prog.witness do
    throwError "unexpected references: {cs}"

-- Read back, with each named program decoded once.
run_meta readsBack ``importerClaim ``AnyProgram importer

-- References do not change the commitment: the digest is that of the tree written out in full.
#guard importer.tree.digest =
  107121619821525636278675429082581073737704130627757377093755612694220353484397

/-- A program that inspects a named program instead of placing it cannot be named. -/
def inspects : Stmt Empty 64 := match thousand with | .seq a _ => a | _ => .skip

/-- error: the kernel could not check the tree of `CaliperConcrete.Sum.inspects`. A program it mentions by name ([CaliperConcrete.Sum.thousand]) may be inspected rather than placed in `CaliperConcrete.Sum.inspects`; inline that program. -/
#guard_msgs in
concrete_program inspects

-- The refusal leaves nothing behind.
run_meta do
  let env ← Lean.getEnv
  if env.contains `CaliperConcrete.Sum.inspects.witness ||
      env.contains `CaliperConcrete.Sum.inspects.witness_eq then
    throwError "a refused program left declarations behind"

/-- A tree constant whose value is not written out is refused, although the claim is true:
`#check_claim` reads every named witness from its definition. -/
noncomputable def notWrittenOut : Tree :=
  Classical.choose (⟨thousand.witness, rfl⟩ : ∃ t, t = thousand.witness)

theorem notWrittenOut_eq : notWrittenOut = thousand.witness :=
  Classical.choose_spec (⟨thousand.witness, rfl⟩ : ∃ t, t = thousand.witness)

theorem notWrittenOutClaim :
    AnyProgram 34072996403697460629434382900460948166647304397771571235328328965674644707274 :=
  ⟨notWrittenOut, ⟨thousand, thousand.witness_eq.trans notWrittenOut_eq.symm, trivial⟩,
    notWrittenOut_eq ▸ thousand.witness.concrete⟩

/-- error: `CaliperConcrete.Sum.notWrittenOutClaim`: `CaliperConcrete.Sum.notWrittenOut` is not written out: not a witness term -/
#guard_msgs in
#check_claim notWrittenOutClaim : AnyProgram

/-- `p ;; p`, `n` times over: `n + 1` distinct statements, `2 ^ n` moves written out. -/
def doubling : ℕ → Stmt Empty 64
  | 0 => .mov 0 1
  | n + 1 => let p := doubling n; .seq p p

/-- A million moves, built with sharing and not named in parts: the encoder visits each object
once, and the kernel checks the tree without expanding it. -/
def million : Stmt Empty 64 := doubling 20

/-- info: `CaliperConcrete.Sum.million` is written out as `CaliperConcrete.Sum.million.witness`, digest 62071572002328010715027603654270998624019321242179446338587555139774397867031 -/
#guard_msgs in
concrete_program million

theorem millionClaim :
    AnyProgram 62071572002328010715027603654270998624019321242179446338587555139774397867031 :=
  any_claim million

/-! The claim's DAG is one reference, to `million.witness`, whose DAG has 24 nodes
(21 statements, 3 numbers); it decodes to a statement whose two halves are one object at every
level. -/
run_meta do
  let (_, g) ← Concrete.Check.check ``millionClaim (Lean.mkConst ``AnyProgram)
  let .ok h := Witness.readDag (← Lean.getConstInfo ``million.witness).value!
    | throwError "not a witness term"
  unless g.nodes.size == 1 && h.nodes.size == 24 do
    throwError "the DAGs have {g.nodes.size} and {h.nodes.size} nodes"
  let some q ← (Stmt.ofDagNamed? Empty 64 g).run' {} | throwError "not decoded"
  let rec shared : Stmt Empty 64 → ℕ → Bool
    | .seq a b, n + 1 => Witness.addr a == Witness.addr b && shared a n
    | a, 0 => a == .mov 0 1
    | _, _ => false
  unless shared q 20 do throwError "decodes to another program, or without sharing"

/-! ## Building a program in steps

A generator commits a program piece by piece with `defineProgram`: chunks first, then pairs of
earlier pieces, each mentioning its parts by name. No step reads an earlier piece again or holds
the whole program, so the cost is linear in the program and the memory in use does not grow with
it. -/

/-- Eight instructions for chunk `i`. -/
def block (i : ℕ) : Stmt Empty 64 :=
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
      discard <| defineProgram c <| mkApp4 (mkConst ``Stmt.seq) (mkConst ``Empty) (mkNatLit 64)
        (mkConst layer[2 * k]!) (mkConst layer[2 * k + 1]!)
      next := next.push c
    layer := next
  return layer[0]!

run_meta discard <| generate `CaliperConcrete.Sum.gen 16

/-- The same program in one piece, for comparison. -/
def whole : ℕ → ℕ → Stmt Empty 64
  | i, 0 => block i
  | i, k + 1 => .seq (whole i k) (whole (i + 2 ^ k) k)

theorem genClaim :
    AnyProgram 92988932376077661571550177821622890458540434859727565700481193572225645970811 :=
  any_claim gen.node14

/-- info: accepted: `CaliperConcrete.Sum.genClaim` commits to 92988932376077661571550177821622890458540434859727565700481193572225645970811 -/
#guard_msgs (substring := true) in
#check_claim genClaim : AnyProgram

-- The pieces add up to the program written in one piece, with the same commitment.
run_meta readsBack ``genClaim ``AnyProgram (whole 0 4)
#guard (whole 0 4).tree.digest =
  92988932376077661571550177821622890458540434859727565700481193572225645970811

/-! ## Named leaves

Concrete lets any named witness stand for a subtree, a number included. A tree that names its
tag or a register is still the program's tree, so its claim is accepted, and it decodes back. -/

/-- The number `0`, named. -/
def tagZero : Concrete.Tree := .leaf []
/-- info: `CaliperConcrete.Sum.tagZero` is a named witness with digest 94489558978114413859232861766152864244684886945114881688043395663883097494365 -/
#guard_msgs in
concrete_witness tagZero

/-- `skip`, with its tag named. -/
def namedSkip : Concrete.Tree := .node [tagZero]
/-- info: `CaliperConcrete.Sum.namedSkip` is a named witness with digest 48787060154890615460026460191709304629121112690527883337433383751994323133203 -/
#guard_msgs in
concrete_witness namedSkip

theorem namedSkipClaim :
    AnyProgram 48787060154890615460026460191709304629121112690527883337433383751994323133203 :=
  ⟨namedSkip, ⟨.skip, rfl, trivial⟩, namedSkip.concrete⟩

/-- info: accepted: `CaliperConcrete.Sum.namedSkipClaim` commits to 48787060154890615460026460191709304629121112690527883337433383751994323133203 -/
#guard_msgs (substring := true) in
#check_claim namedSkipClaim : AnyProgram
run_meta readsBack ``namedSkipClaim ``AnyProgram (.skip : Stmt Empty 64)

/-- Register `3`, named. -/
def reg3 : Concrete.Tree := .leaf [BitVec.ofNat (nat_lit 8) (nat_lit 3)]
/-- info: `CaliperConcrete.Sum.reg3` is a named witness with digest 95232764969544573802726956679595390108016847104616116472486846351239425946531 -/
#guard_msgs in
concrete_witness reg3

/-- `mov 3 1 ;; mov 2 3`, both instructions referring to the one named register. -/
def namedMovs : Concrete.Tree :=
  .node [.leaf [BitVec.ofNat (nat_lit 8) (nat_lit 1)],
    .node [.leaf [BitVec.ofNat (nat_lit 8) (nat_lit 4)], reg3, .leaf [BitVec.ofNat (nat_lit 8) (nat_lit 1)]],
    .node [.leaf [BitVec.ofNat (nat_lit 8) (nat_lit 4)], .leaf [BitVec.ofNat (nat_lit 8) (nat_lit 2)], reg3]]
/-- info: `CaliperConcrete.Sum.namedMovs` is a named witness with digest 70437689145128626356456113580336022727611942310861116221669121776548879472298 -/
#guard_msgs in
concrete_witness namedMovs

theorem namedMovsClaim :
    AnyProgram 70437689145128626356456113580336022727611942310861116221669121776548879472298 :=
  ⟨namedMovs, ⟨.mov 3 1 ;; .mov 2 3, rfl, trivial⟩, namedMovs.concrete⟩

/-- info: accepted: `CaliperConcrete.Sum.namedMovsClaim` commits to 70437689145128626356456113580336022727611942310861116221669121776548879472298 -/
#guard_msgs (substring := true) in
#check_claim namedMovsClaim : AnyProgram
run_meta readsBack ``namedMovsClaim ``AnyProgram (.mov 3 1 ;; .mov 2 3 : Stmt Empty 64)

end CaliperConcrete.Sum
