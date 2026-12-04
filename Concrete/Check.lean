import Lean
import Concrete.Basic
import Concrete.Hex
import Concrete.Witness

/-!
# The numeral check

The one check made outside the kernel. A claim is accepted when it is a theorem whose type is
`claim D`, where `claim : Nat → Prop` is a constant fixed by the verifier and `D` is a numeral
below `2 ^ 256`, and its proof uses only the standard axioms. For example, with

    def FactorClaim : Nat → Prop := ClaimNat HasFactor

a theorem `FactorClaim 2588…7409` is accepted for the claim `FactorClaim`.

The digest is read from the theorem's type. The axioms are collected from its proof and the
proofs it depends on.

The claim, unfolded, must be `∃ t : Tree, Q t ∧ ConcreteTree t D`, `∃ n : Nat, Q n ∧
ConcreteNat n D`, or state its value (`ConcreteTree T D`, `ConcreteNat n D`). For an existential
claim the proof must be `Exists.intro _ _ W _` with `W` written out (`Concrete.Witness`): a
numeral, or a witness term for a tree. `check` reads it back, so an accepted claim comes with
the committed value, as a `Dag` for a tree. A named witness in the term is read from its own
definition, which must be written out in turn; the registry of named witnesses is not
consulted. A program or other value is claimed through its tree: `Q` decodes the tree and
states the property of the result.

The verifier must fix all of `claim` and everything it depends on, including how values become
trees. 
`#check_claim` runs in the claimant's own Lean process, so it only reports on files whose
imports are trusted: an imported module can run code, and Lean can add declarations without
kernel checking. For untrusted submissions, first replay them through the kernel with standard
tooling (`leanchecker --fresh`, or a comparator), then run `check` on the replayed declaration
in an environment the verifier controls. `collectAxioms` uses stored summaries for imported
declarations, so the axioms must be collected where the submission's declarations are local,
not imported from its files.
-/

namespace Concrete.Check

open Lean Elab Command Meta

/-- `some n` when `e` is the numeral `n`: a raw literal, or `OfNat.ofNat Nat n instOfNatNat`
exactly. -/
def numeral? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e.rawNatLit? with
  | some n => some n
  | none =>
    match e.nat? with
    | some n => if e == mkNatLit n then some n else none
    | none => none

/-- The axioms a claim may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The witness written in a claim's proof. -/
inductive Extracted where
  /-- The claim states its value: `ConcreteTree T D` or `ConcreteNat n D`. -/
  | stated
  | nat (n : Nat)
  | tree (g : Witness.Dag)

/-- Unfold definitions, at any transparency, until the head is `Exists`, `ConcreteTree` or
`ConcreteNat`. -/
partial def unfoldClaim (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if e.isAppOf ``Exists || e.isAppOfArity ``ConcreteTree 2 || e.isAppOfArity ``ConcreteNat 2 then
    return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e => unfoldClaim e
  | none => throwError "unsupported claim:{Witness.shown e}"

/-- The kinds of claims the check accepts. -/
inductive Shape where
  /-- `∃ t : Tree, Q t ∧ ConcreteTree t D` -/
  | tree
  /-- `∃ n : Nat, Q n ∧ ConcreteNat n D` -/
  | nat
  /-- `ConcreteTree T D` or `ConcreteNat n D` -/
  | stated

/-- The shape of the claim `ty` with digest `d`. The witness of an existential claim is exactly
the committed value, so extracting it gives the committed tree or number. -/
def shape (ty d : Expr) : MetaM Shape := do
  let e ← unfoldClaim ty
  if !e.isAppOf ``Exists then
    unless e.appArg! == d do throwError "the claim does not commit to its digest:{Witness.shown e}"
    return .stated
  let fail {α} : MetaM α := throwError
    "the claim is not `∃ t, Q t ∧ ConcreteTree t D` or `∃ n, Q n ∧ ConcreteNat n D`:{Witness.shown e}"
  let .app (.app (.const ``Exists [.succ .zero]) α) (.lam _ _ body _) := e | fail
  let .app (.app (.const ``And []) _) c := body | fail
  let commits (k : Name) := c.isAppOfArity k 2 && c.appFn!.appArg! == .bvar 0 && c.appArg! == d
  if α == Witness.treeTy && commits ``ConcreteTree then return .tree
  if α == mkConst ``Nat && commits ``ConcreteNat then return .nat
  fail

/-- The witness of a proof of an existential: `Exists.intro α p W h` with `W` a numeral or a
witness term. -/
def extract (env : Environment) (value : Expr) : Except String Extracted :=
  match value.consumeMData with
  | .app (.app (.app (.app (.const ``Exists.intro [.succ .zero]) α) _) w) _ =>
    if α == mkConst ``Nat then
      match numeral? w with
      | some n => .ok (.nat n)
      | none => .error "the witness is not a numeral"
    else if α == Witness.treeTy then (.tree ·.1) <$> Witness.readWitness env w
    else .error "the witness is neither a number nor a tree"
  | _ => .error "the proof is not `Exists.intro` with the witness written out"

/-- Check that the theorem `decl` proves `claim D` with `D` a numeral below `2 ^ 256`, using
only the standard axioms. The claim must have one of the forms of `Shape`; for an existential
claim, the proof must write its witness, which is returned. `claim` must be closed. -/
def check (decl : Name) (claim : Expr) : MetaM (Nat × Extracted) := do
  let some info := (← getEnv).find? decl
    | throwError "`{decl}` not found"
  let .thmInfo thm := info
    | throwError "`{decl}` is not a theorem"
  for ax in ← collectAxioms decl do
    unless allowedAxioms.contains ax do
      throwError "`{decl}` depends on the axiom `{ax}`"
  let .app f dE := info.type
    | throwError "`{decl}` does not prove the expected claim:{Witness.shown info.type}"
  unless f == claim do
    throwError "`{decl}` does not prove the expected claim:{Witness.shown info.type}"
  let some d := numeral? dE
    | throwError "the digest in `{decl}` is not a numeral:{Witness.shown dE}"
  unless d < 2 ^ 256 do throwError "the digest {d} is not below 2 ^ 256"
  let sh ← shape info.type dE
  if sh matches .stated then return (d, .stated)
  let w ← match extract (← getEnv) thm.value with
    | .ok w => pure w
    | .error msg => throwError "`{decl}`: {msg}"
  -- The kernel has checked this; recomputing it guards the reading of the witness.
  let d' := match w with
    | .tree g => some g.digest
    | .nat n => some (Tree.ofNat n).digest
    | .stated => none
  unless d' == some d do throwError "`{decl}`: the witness read has digest {d'}, not {d}"
  match sh, w with
  | .tree, .tree _ | .nat, .nat _ => return (d, w)
  | _, _ => throwError "`{decl}`: the witness has the wrong type"

/-- `#check_claim thm : claim` runs `check` with `claim` elaborated here. -/
elab "#check_claim " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  let (d, w) ← liftTermElabM <| check decl claim
  let w := match w with
    | .stated => m!""
    | .nat n => m!"; witness {n}"
    | .tree g => m!"; witness of {g.nodes.size} distinct nodes, {g.leaves} leaves, digest {g.digest}"
  logInfo m!"accepted: `{decl}` commits to {d} (SHA3-256 {toHex d}){w}"

end Concrete.Check
