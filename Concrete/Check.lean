import Lean
import Concrete.Basic
import Concrete.Witness

/-!
# The numeral check

The one check made outside the kernel. A claim is accepted when it is a theorem whose type is
`claim D`, where `claim : Nat → Prop` is a constant fixed by the verifier and `D` is a numeral
below `2 ^ 256`, and its proof uses only the standard axioms. For example, with

    def ProgramClaim : Nat → Prop := ClaimTree IsGoodProgram

a theorem `ProgramClaim 2588…7409` is accepted for the claim `ProgramClaim`.

The digest is read from the theorem's type. The axioms are collected from its proof and the
proofs it depends on.

The claim, unfolded, must be `∃ t : Tree, Q t ∧ ConcreteTree t D`, and its proof must be
`Exists.intro _ _ W _` with `W` written out as a witness term (`Concrete.Witness`). `check`
reads it back, so an accepted claim comes with the committed tree, as a `Dag`. A named witness
in the term is read from its own definition, which must be written out in turn. A program or
other value is claimed through its tree: `Q` decodes the tree and states the property of the
result.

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

/-- Unfold definitions, at any transparency, until the head is `Exists`. -/
partial def unfoldClaim (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  if e.isAppOf ``Exists then return e
  match ← withTransparency .all (unfoldDefinition? e) with
  | some e => unfoldClaim e
  | none => throwError "unsupported claim:{Witness.shown e}"

/-- Check that the claim `ty` with digest `d` is `∃ t : Tree, Q t ∧ ConcreteTree t d`. Its
witness is then exactly the committed tree. -/
def checkShape (ty d : Expr) : MetaM Unit := do
  let e ← unfoldClaim ty
  let fail {α} : MetaM α :=
    throwError "the claim is not `∃ t, Q t ∧ ConcreteTree t D`:{Witness.shown e}"
  let .app (.app (.const ``Exists [.succ .zero]) α) (.lam _ _ body _) := e | fail
  let .app (.app (.const ``And []) _) c := body | fail
  unless α == Witness.treeTy && c.isAppOfArity ``ConcreteTree 2 &&
      c.appFn!.appArg! == .bvar 0 && c.appArg! == d do fail

/-- The witness of a proof of an existential, `Exists.intro Tree p W h` with `W` a witness
term, read as a `Dag`. -/
def extract (env : Environment) (value : Expr) : Except String Witness.Dag :=
  match value.consumeMData with
  | .app (.app (.app (.app (.const ``Exists.intro [.succ .zero]) α) _) w) _ =>
    if α == Witness.treeTy then (·.1) <$> Witness.readWitness env w
    else .error "the witness is not a tree"
  | _ => .error "the proof is not `Exists.intro` with the witness written out"

/-- Check that the theorem `decl` proves `claim D` with `D` a numeral below `2 ^ 256`, using
only the standard axioms, that the claim is `∃ t : Tree, Q t ∧ ConcreteTree t D`, and that the
proof writes its witness out. Returns `D` and the witness. `claim` must be closed. -/
def check (decl : Name) (claim : Expr) : MetaM (Nat × Witness.Dag) := do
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
  checkShape info.type dE
  let g ← match extract (← getEnv) thm.value with
    | .ok g => pure g
    | .error msg => throwError "`{decl}`: {msg}"
  -- The kernel has checked this; recomputing it guards the reading of the witness.
  unless g.digest == d do throwError "`{decl}`: the witness read has digest {g.digest}, not {d}"
  return (d, g)

/-- `#check_claim thm : claim` runs `check` with `claim` elaborated here. -/
elab "#check_claim " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  let (d, g) ← liftTermElabM <| check decl claim
  logInfo m!"accepted: `{decl}` commits to {d}; witness of {g.nodes.size} distinct nodes, \
    {g.leaves} leaves"

end Concrete.Check
