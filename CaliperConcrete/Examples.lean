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
`prog.witness`; the claim `ConcreteRuntime sumSpec prog D` is proved by hashing it and checked
by `#check_runtime`, and the two bounds recombine into one `ProbTriple`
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

/-- info: `CaliperConcrete.Sum.prog` is written out as `CaliperConcrete.Sum.prog.witness`, digest 0xdcdcc4e91e1b1f6b5b2a2001119ed0be90741072a9b80f7d1e7c234dc2edc1ee -/
#guard_msgs in
concrete_program prog

/-- The claim, as a predicate on the digest. -/
def SumClaim : ℕ → Prop := ConcreteRuntime sumSpec prog

/-- The digest is that of `prog`'s tree, written out as `prog.witness`. -/
theorem sumClaim :
    SumClaim 0xdcdcc4e91e1b1f6b5b2a2001119ed0be90741072a9b80f7d1e7c234dc2edc1ee :=
  ⟨holds, by rw [prog.witness_eq]; concrete_tree⟩

/-- info: accepted: `CaliperConcrete.Sum.sumClaim`: `prog` meets the specification, digest 0xdcdcc4e91e1b1f6b5b2a2001119ed0be90741072a9b80f7d1e7c234dc2edc1ee -/
#guard_msgs in
#check_runtime sumClaim : SumClaim

/-- The same theorem against another claim is refused. -/
def OtherClaim : ℕ → Prop := ConcreteRuntime sumSpec (prog ;; .skip)

/-- error: `CaliperConcrete.Sum.sumClaim` does not prove the expected claim:
  SumClaim 99898892069691920786024289800842621194352333727073761195862806194533067244014 -/
#guard_msgs in
#check_runtime sumClaim : OtherClaim

/-- A digest that is not a numeral is refused. -/
theorem sumClaimSymbolic :
    SumClaim (0xdcdcc4e91e1b1f6b5b2a2001119ed0be90741072a9b80f7d1e7c234dc2edc1ee + 0) :=
  sumClaim

/-- error: the digest in `CaliperConcrete.Sum.sumClaimSymbolic` is not a numeral:
  99898892069691920786024289800842621194352333727073761195862806194533067244014 + 0 -/
#guard_msgs in
#check_runtime sumClaimSymbolic : SumClaim

private unsafe def evalDagTestImpl (f : Lean.Expr) : Lean.MetaM (Witness.Dag → Bool) := do
  Lean.Meta.evalExpr _ (← Lean.mkArrow (Lean.mkConst ``Witness.Dag) (Lean.mkConst ``Bool)) f

@[implemented_by evalDagTestImpl]
private opaque evalDagTest (f : Lean.Expr) : Lean.MetaM (Witness.Dag → Bool)

open Lean Elab Meta in
/-- The claim's tree, read back by `#check_claim` and decoded, is `p`. The port type, width and
`Encodable` instance are the claim's, read from its definition, not found at the call site. -/
def readsBack (claimThm claim : Name) (p : Term) : TermElabM Unit := do
  let (_, g) ← Concrete.Check.check claimThm (mkConst claim)
  let some c := (← getConstInfo claim).value?.bind (·.find? (·.isAppOf ``ConcreteProgram))
    | throwError "`{claim}` is not a `ConcreteProgram` claim"
  let #[ι, w, inst] := c.getAppArgs.extract 0 3 | throwError "unexpected claim {c}"
  let pE ← Term.elabTermEnsuringType p (mkApp2 (mkConst ``Stmt) ι w)
  Term.synthesizeSyntheticMVarsNoPostponing
  let pE ← instantiateMVars pE
  let f ← withLocalDeclD `g (mkConst ``Witness.Dag) fun gv => do
    let dec := mkApp4 (mkConst ``Stmt.ofDag?) ι inst w gv
    mkLambdaFVars #[gv] (← mkAppM ``BEq.beq #[dec, ← mkAppM ``Option.some #[pE]])
  unless (← evalDagTest f) g do throwError "decodes to another program"

/-- A consumer of the claim gets `prog`'s digest and both bounds, as one `ProbTriple`. -/
example {D : ℕ} (h : SumClaim D) : ConcreteTree prog.tree D ∧ ∀ i,
    ProbTriple sumSpec.S sumSpec.I sumSpec.C (sumSpec.Pre i) prog (sumSpec.Post i)
      ((6 * i.1.size + 5 : ℕ) : ℝ≥0∞) 0 0 :=
  ⟨h.2, h.runtime.probTriple (T := fun i : sumSpec.Input => ((6 * i.1.size + 5 : ℕ) : ℝ≥0∞))
    (B := fun _ => (0, 0)) rfl rfl⟩

/-! ## Imports, size and sharing -/

/-- Claims only that the program is written out. -/
def AnyProgram : ℕ → Prop := ConcreteProgram (ι := Empty) (w := 64) fun _ => True

/-- A claim for the named program `p`. -/
macro "any_claim " p:ident : term =>
  `(⟨$(Lean.mkIdent (p.getId ++ `witness)), ⟨$p, $(Lean.mkIdent (p.getId ++ `witness_eq)), trivial⟩,
    by concrete_tree⟩)

/-- `n` moves, then `skip`, nested to the right: a tree of depth `n`. -/
def line : ℕ → Stmt Empty 64
  | 0 => .skip
  | n + 1 => .seq (.mov 0 1) (line n)

/-- A thousand instructions. -/
def thousand : Stmt Empty 64 := line 1000

/-- info: `CaliperConcrete.Sum.thousand` is written out as `CaliperConcrete.Sum.thousand.witness`, digest 0x5c4e1fe428e7ddac65f70c96fe0ff8327fb4f256c9ec09e81b84de62b45d79f1 -/
#guard_msgs in
concrete_program thousand

/-- `prog` and `thousand`, each twice, around a move. Naming it reads neither again: they are
references in its tree, and the kernel does not unfold them. -/
def importer : Stmt Empty 64 := .seq thousand (.seq prog (.seq (.mov 3 4) (.seq prog thousand)))

/-- info: `CaliperConcrete.Sum.importer` is written out as `CaliperConcrete.Sum.importer.witness`, digest 0xcf3970d19af470c9dd5e34e574ec566f6e2c154ad0bb6883e481138f40823889 -/
#guard_msgs in
concrete_program importer

theorem importerClaim :
    AnyProgram 0xcf3970d19af470c9dd5e34e574ec566f6e2c154ad0bb6883e481138f40823889 :=
  any_claim importer

/-- info: accepted: `CaliperConcrete.Sum.importerClaim` commits to 0xcf3970d19af470c9dd5e34e574ec566f6e2c154ad0bb6883e481138f40823889 -/
#guard_msgs (substring := true) in
#check_claim importerClaim : AnyProgram

-- `thousand` and `prog` are references in the tree of `importer`.
run_meta do
  let cs := (← Lean.getConstInfo ``importer.witness).value!.getUsedConstants
  unless cs.contains ``thousand.witness && cs.contains ``prog.witness do
    throwError "unexpected references: {cs}"

-- Read back, with each named program read once.
run_elab readsBack ``importerClaim ``AnyProgram (← `(importer))

-- References do not change the commitment: the digest is that of the tree written out in full.
#guard importer.tree.digest? = some
  0xcf3970d19af470c9dd5e34e574ec566f6e2c154ad0bb6883e481138f40823889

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
    AnyProgram 0x5c4e1fe428e7ddac65f70c96fe0ff8327fb4f256c9ec09e81b84de62b45d79f1 :=
  ⟨notWrittenOut, ⟨thousand, thousand.witness_eq.trans notWrittenOut_eq.symm, trivial⟩,
    by rw [notWrittenOut_eq]; concrete_tree⟩

/-- error: `CaliperConcrete.Sum.notWrittenOutClaim`: not a witness term -/
#guard_msgs in
#check_claim notWrittenOutClaim : AnyProgram

/-- `p ;; p`, `n` times over: `n + 1` distinct statements, `2 ^ n` moves written out. -/
def doubling : ℕ → Stmt Empty 64
  | 0 => .mov 0 1
  | n + 1 => let p := doubling n; .seq p p

/-- A million moves, built with sharing and not named in parts: the encoder visits each object
once, and the kernel checks the tree without expanding it. -/
def million : Stmt Empty 64 := doubling 20

/-- info: `CaliperConcrete.Sum.million` is written out as `CaliperConcrete.Sum.million.witness`, digest 0x16b9fb8b6df31935d73acc0b1442feba76525f510956372312810308bf156f5d -/
#guard_msgs in
concrete_program million

theorem millionClaim :
    AnyProgram 0x16b9fb8b6df31935d73acc0b1442feba76525f510956372312810308bf156f5d :=
  any_claim million

/-! The claim's DAG is that of `million.witness`, 24 nodes (21 statements, 3 numbers), read
through the name; it decodes to a statement whose two halves are one object at every level. -/
run_meta do
  let env ← Lean.getEnv
  let (_, g) ← Concrete.Check.check ``millionClaim (Lean.mkConst ``AnyProgram)
  let .ok h := Witness.readDag env (← Lean.getConstInfo ``million.witness).value!
    | throwError "not a witness term"
  unless g.nodes.size == 24 && h.nodes.size == 24 do
    throwError "the DAGs have {g.nodes.size} and {h.nodes.size} nodes"
  let some q := Stmt.ofDag? Empty 64 g | throwError "not decoded"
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
    AnyProgram 0xbf9031cfd89b7b2a527bbfb5af3196e28a4233b43900ecc2257b21dad00ffc9b :=
  any_claim gen.node14

/-- info: accepted: `CaliperConcrete.Sum.genClaim` commits to 0xbf9031cfd89b7b2a527bbfb5af3196e28a4233b43900ecc2257b21dad00ffc9b -/
#guard_msgs (substring := true) in
#check_claim genClaim : AnyProgram

-- The pieces add up to the program written in one piece, with the same commitment.
run_elab readsBack ``genClaim ``AnyProgram (← `((whole 0 4)))
#guard (whole 0 4).tree.digest? = some
  0xbf9031cfd89b7b2a527bbfb5af3196e28a4233b43900ecc2257b21dad00ffc9b

/-! ## Named leaves

Concrete lets any named witness stand for a subtree, a number included. A tree that names its
tag or a register is still the program's tree, so its claim is accepted, and it decodes back. -/

/-- The number `0`, named. -/
def tagZero : Concrete.Tree := .leaf []
/-- info: `CaliperConcrete.Sum.tagZero` is a named witness with digest 0xa8d09c0cea22ae3e1d85788ed488e3b16d32bf23f1e9c2566d83bfdb792cc12f -/
#guard_msgs in
concrete_witness tagZero

/-- `skip`, with its tag named. -/
def namedSkip : Concrete.Tree := .node [tagZero]
/-- info: `CaliperConcrete.Sum.namedSkip` is a named witness with digest 0x52191f64f9ed18a01cf17ed819d62f155766450f496df192fd06f20e5d6d6428 -/
#guard_msgs in
concrete_witness namedSkip

theorem namedSkipClaim :
    AnyProgram 0x52191f64f9ed18a01cf17ed819d62f155766450f496df192fd06f20e5d6d6428 :=
  ⟨namedSkip, ⟨.skip, rfl, trivial⟩, by concrete_tree⟩

/-- info: accepted: `CaliperConcrete.Sum.namedSkipClaim` commits to 0x52191f64f9ed18a01cf17ed819d62f155766450f496df192fd06f20e5d6d6428 -/
#guard_msgs (substring := true) in
#check_claim namedSkipClaim : AnyProgram
run_elab readsBack ``namedSkipClaim ``AnyProgram (← `((.skip : Stmt Empty 64)))

/-- Register `3`, named. -/
def reg3 : Concrete.Tree := .leaf [BitVec.ofNat (nat_lit 8) (nat_lit 3)]
/-- info: `CaliperConcrete.Sum.reg3` is a named witness with digest 0x151fc958ad33cfc54c90749aa80f6aa3c2477700e25ac0ceb82664c8f4c8805a -/
#guard_msgs in
concrete_witness reg3

/-- `mov 3 1 ;; mov 2 3`, both instructions referring to the one named register. -/
def namedMovs : Concrete.Tree :=
  .node [.leaf [BitVec.ofNat (nat_lit 8) (nat_lit 1)],
    .node [.leaf [BitVec.ofNat (nat_lit 8) (nat_lit 4)], reg3, .leaf [BitVec.ofNat (nat_lit 8) (nat_lit 1)]],
    .node [.leaf [BitVec.ofNat (nat_lit 8) (nat_lit 4)], .leaf [BitVec.ofNat (nat_lit 8) (nat_lit 2)], reg3]]
/-- info: `CaliperConcrete.Sum.namedMovs` is a named witness with digest 0xa937f769970e3ee27a1fd5b6b97a2e2615b80e89d793807d2e89cfb44fbf392a -/
#guard_msgs in
concrete_witness namedMovs

theorem namedMovsClaim :
    AnyProgram 0xa937f769970e3ee27a1fd5b6b97a2e2615b80e89d793807d2e89cfb44fbf392a :=
  ⟨namedMovs, ⟨.mov 3 1 ;; .mov 2 3, rfl, trivial⟩, by concrete_tree⟩

/-- info: accepted: `CaliperConcrete.Sum.namedMovsClaim` commits to 0xa937f769970e3ee27a1fd5b6b97a2e2615b80e89d793807d2e89cfb44fbf392a -/
#guard_msgs (substring := true) in
#check_claim namedMovsClaim : AnyProgram
run_elab readsBack ``namedMovsClaim ``AnyProgram (← `((.mov 3 1 ;; .mov 2 3 : Stmt Empty 64)))

-- Numbers are big-endian without leading zero bytes: `256` is the leaf `[1, 0]`, `0` is empty.
#guard match (.mov 256 0 : Stmt Empty 64).tree with
  | .node [.leaf [4], .leaf [1, 0], .leaf []] => true
  | _ => false
#guard (.mov 256 0 : Stmt Empty 64).tree.digest? = some
  0x2e8343a19991d370a14691a6f39950d052e8fcf52a4802d0869c76f1a2ec88dd

end CaliperConcrete.Sum
