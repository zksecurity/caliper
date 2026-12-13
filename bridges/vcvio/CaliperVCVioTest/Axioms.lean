import CaliperVCVio
import CaliperVCVio.OracleBounds
import CaliperVCVio.Fork
import CaliperVCVioExamples

/-!
# Axiom audit of the bridge

Built by `lake build` (the `CaliperVCVioTest` library is a default target); alone with
`lake build CaliperVCVioTest.Axioms`.

1. `#print axioms` for the headline theorems of every module. The expected answer is a subset
   of `[propext, Classical.choice, Quot.sound]`.
2. `#audit_bridge_axioms` scans **every** theorem and definition declared in a
   `CaliperVCVio.*` or `CaliperVCVioExamples.*` module (the bridge and its examples). It
   reports how many it checked and logs an error (failing the build) if any of them depends on
   an axiom outside the standard three, or if those modules declare an `axiom`. There are no
   exceptions: the one unproved statement, `ForkAdequacy`, is a `Prop`, not a theorem.
-/

namespace CaliperVCVio.Test

open Lean Elab Command

/-- Scan every theorem and definition of the bridge for non-standard axioms. -/
elab "#audit_bridge_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  let mut checkedDefs : ℕ := 0
  let mut modules : Std.HashSet Name := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CaliperVCVio).isPrefixOf mod || (`CaliperVCVioExamples).isPrefixOf mod do continue
    if ci matches .axiomInfo _ then
      bad := bad.push (name, #[name])
      continue
    let isThm := ci matches .thmInfo _
    unless isThm || ci matches .defnInfo _ || ci matches .opaqueInfo _ do continue
    if isThm then checked := checked + 1 else checkedDefs := checkedDefs + 1
    modules := modules.insert mod
    let axs ← liftCoreM (collectAxioms name)
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do bad := bad.push (name, extra)
  if bad.isEmpty then
    logInfo m!"checked {checked} theorems and {checkedDefs} definitions in {modules.size} \
      CaliperVCVio/CaliperVCVioExamples modules: all depend only on propext, Classical.choice, Quot.sound"
  else
    logError m!"checked {checked} theorems and {checkedDefs} definitions in {modules.size} \
      modules; non-standard axioms in: {bad.toList}"

end CaliperVCVio.Test

open Caliper CaliperVCVio

-- Spec
#print axioms implEquivRaw
#print axioms toQueryImpl_ofHandler
#print axioms toPMF_simulateQ
#print axioms ofHandler'_eq
#print axioms ofHandler'_lossless
#print axioms ofHandler_apply_some
-- Walk
#print axioms walk_denote_iff
#print axioms walk_denote_sound
#print axioms walk_denote_complete
#print axioms walk_denote_mono
#print axioms run_complete_fuel
-- Adequacy
#print axioms law_eq_tsum_trace
#print axioms denoteLaw_eq_tsum
#print axioms denoteLaw_mono
#print axioms adequacy
#print axioms adequacy_fuel
#print axioms wp_clockout_le
#print axioms ProbTriple.clock_mass
#print axioms ProbTriple.denote_success
#print axioms denoteLaw_eq_wpT_of_time_le
#print axioms denoteLaw_eq_clock
#print axioms ProbTriple.denote_success_fuel
-- EvalDist
#print axioms evalDist_eq_toPMF
#print axioms PMF.lintegral_toMeasure
#print axioms adequacy_evalDist
#print axioms adequacy_evalDist_fuel
#print axioms adequacy_evalDist_of_time_le
#print axioms prEvent_eq_tsum
#print axioms prEvent_success
#print axioms ProbTriple.prEvent_success
#print axioms lintegral_runOpt
#print axioms lintegral_evalDist_runOpt
#print axioms lintegral_getD_eq
#print axioms mem_support_of_toPMF_ne_zero
#print axioms ofHandler_support
-- Bounds
#print axioms denote_isTotalQueryBound
#print axioms denote_isQueryBoundP_clock
#print axioms denote_isQueryBoundP_oracle
-- Word
#print axioms WordIface.impl_arg
#print axioms WordIface.simulateQ_impl
#print axioms WordIface.decode_isTotalQueryBound
#print axioms WordIface.decode_denote_isTotalQueryBound
#print axioms WordIface.typed_denote_isTotalQueryBound
#print axioms WordIface.runVCV_impl
#print axioms WordIface.adequacy_typed
#print axioms WordIface.toImpl_liftOpt_lossless
#print axioms Codec.enc_injective
-- Lift
#print axioms comapLawfulSubSpec
#print axioms toQueryImpl_comap
#print axioms Embed.toRaw_step
#print axioms denote_mapO
#print axioms ofHandler_sumWords
#print axioms WordIface.impl_sum_inl
-- Tape
#print axioms toPMF_uniformSample_bitVec
#print axioms ofHandler'_tapeHandler
#print axioms wpT_congr_wellFormed
#print axioms wpT_tapeHandler
#print axioms ProbTriple.tapeHandler_iff
#print axioms unifSpec_subSpec
-- Link
#print axioms denote_subst
#print axioms denote_eq_denoteWith
#print axioms denote_link
#print axioms denote_subst_factor
#print axioms denoteQuery_eq_callOfHandler
#print axioms denoteWith_congr
#print axioms denote_subst_factor_pass
#print axioms renameHandler_factor
#print axioms denote_subst_factor_rename
-- Example
#print axioms Example.prog_spec
#print axioms Example.prog_success
#print axioms Example.prog_success_pr
#print axioms Example.prog_success_markov
#print axioms Example.prog_queryBound
#print axioms Example.world_eq
-- Fork
#print axioms wp_seededFork_le_seededForkRaw
#print axioms lintegral_seededFork_le_seededForkRaw

-- Examples/RandomOracle
#print axioms CaliperVCVioExamples.RandomOracle.roImpl_apply
#print axioms CaliperVCVioExamples.RandomOracle.prog_consistent
#print axioms CaliperVCVioExamples.RandomOracle.collide_prob
#print axioms CaliperVCVioExamples.RandomOracle.prog_consistent_pr
#print axioms CaliperVCVioExamples.RandomOracle.collide_prob_pr
#print axioms CaliperVCVioExamples.RandomOracle.prog_consistent_game_vcvio
-- Examples/Collision
#print axioms CaliperVCVioExamples.Collision.pColl_le_sum
#print axioms CaliperVCVioExamples.Collision.clock_coll_le
#print axioms CaliperVCVioExamples.Collision.coll_le_of_time
#print axioms CaliperVCVioExamples.Collision.coll_le_of_probTriple
#print axioms CaliperVCVioExamples.Collision.game_le_of_time
#print axioms CaliperVCVioExamples.Collision.game_le_of_probTriple

-- Every theorem of the bridge
#audit_bridge_axioms
