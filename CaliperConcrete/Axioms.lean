import CaliperConcrete.Oracle

/-!
# Axiom audit of `CaliperConcrete`

`#print axioms` for the encoding theorems and the claim theorems, pinned with `#guard_msgs`,
and `#audit_concrete_axioms`, which scans every theorem and definition declared in a
`CaliperConcrete.*` module (the generated `witness_eq` and `witness.concrete` theorems included)
and fails the build if one depends on an axiom outside `propext`, `Classical.choice` and
`Quot.sound`, or if such a module declares an `axiom`. The metaprogram's evaluators
(`evalProg`, `evalCode`, behind `implemented_by`) are opaque definitions without axioms; they are
code, not proof.
-/

namespace CaliperConcrete.Audit

open Lean Elab Command

/-- Scan every theorem and definition of the `CaliperConcrete` library for non-standard axioms,
and reject `axiom` declarations in it. -/
elab "#audit_concrete_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  let mut checkedDefs : ℕ := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CaliperConcrete).isPrefixOf mod do continue
    if ci matches .axiomInfo _ then
      bad := bad.push (name, #[name])
      continue
    let isThm := ci matches .thmInfo _
    unless isThm || ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if isThm then checked := checked + 1 else checkedDefs := checkedDefs + 1
    let axs ← liftCoreM (collectAxioms name)
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do bad := bad.push (name, extra)
  if bad.isEmpty then
    logInfo m!"checked {checked} theorems and {checkedDefs} definitions of CaliperConcrete: \
      standard axioms only"
  else
    logError m!"non-standard axioms in: {bad.toList}"

end CaliperConcrete.Audit

open Caliper

/-- info: 'Caliper.Stmt.ofTree?_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stmt.ofTree?_tree

/-- info: 'Caliper.Stmt.tree_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Stmt.tree_injective

/-- info: 'Caliper.ConcreteProgram.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConcreteProgram.extract

/-- info: 'Caliper.ConcreteRuntime.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ConcreteRuntime.program

/-- info: 'Caliper.Spec.Holds.probTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Spec.Holds.probTriple

/-- info: 'CaliperConcrete.Sum.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaliperConcrete.Sum.holds

/-- info: 'CaliperConcrete.Sum.sumClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaliperConcrete.Sum.sumClaim

/-- info: 'CaliperConcrete.Sum.importerClaim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CaliperConcrete.Sum.importerClaim

/-- info: 'CaliperConcrete.Sum.millionClaim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CaliperConcrete.Sum.millionClaim

/-- info: 'CaliperConcrete.Sum.genClaim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CaliperConcrete.Sum.genClaim

/-- info: 'CaliperConcrete.Oracle.gameHolds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaliperConcrete.Oracle.gameHolds

/-- info: 'CaliperConcrete.Oracle.gameClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaliperConcrete.Oracle.gameClaim

/-- info: 'CaliperConcrete.Oracle.twoGamesClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CaliperConcrete.Oracle.twoGamesClaim


#audit_concrete_axioms
