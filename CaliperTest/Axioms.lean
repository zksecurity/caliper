import Caliper
import CaliperExamples

/-!
# Axiom audit

Imported by the `CaliperTest` root, so `lake build CaliperTest` (and CI's differential job)
runs it; build it alone with `lake build CaliperTest.Axioms`.

Two checks:
1. `#print axioms` for the headline theorems of every module. The expected answer is a
   subset of `[propext, Classical.choice, Quot.sound]`.
2. `#audit_axioms`, which scans **every** theorem and definition declared in a `Caliper.*` or
   `CaliperExamples.*` module. It reports how many it checked and lists each one that depends on
   an axiom outside the standard three (`sorryAx` included), and each `axiom` declared in those
   modules. It logs an error if there is any, so the build of this file fails on a regression.
-/

namespace Caliper.Test

open Lean Elab Command

/-- Scan every theorem and definition of the `Caliper` and `CaliperExamples` libraries for
non-standard axioms, and reject `axiom` declarations in them. -/
elab "#audit_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let libs : List Name := [`Caliper, `CaliperExamples]
  let mut checked : ℕ := 0
  let mut checkedDefs : ℕ := 0
  let mut modules : Std.HashSet Name := {}
  let mut bad : Array (Name × Array Name) := #[]
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless libs.any (·.isPrefixOf mod) do continue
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
      Caliper/CaliperExamples modules: all depend only on propext, Classical.choice, Quot.sound"
  else
    logError m!"checked {checked} theorems and {checkedDefs} definitions in {modules.size} \
      modules; non-standard axioms in: {bad.toList}"

end Caliper.Test

open Caliper

-- Core: syntax and interfaces
#print axioms OSpec.sum_comap_inl
#print axioms Stmt.mapO_comp
#print axioms Stmt.mapO_toEmpty
#print axioms Stmt.staticTime_mapO

-- Core: semantics
#print axioms Exec.deterministic
#print axioms Exec.prefix_unique
#print axioms Exec.coherent
#print axioms Exec.withCostModel
#print axioms Exec.transcript_nil_of_queryFree
#print axioms Exec.respec
#print axioms Exec.query_arity
#print axioms Exec.mapO
#print axioms Exec.of_mapO
#print axioms Exec.peak_le_time
#print axioms Exec.net_le_peak
#print axioms Exec.length_le_time
#print axioms Exec.straight_time_eq
#print axioms Exec.frame_reg
#print axioms Exec.reaches_liveMem_le_peak

-- Core: interpreter
#print axioms run_sound
#print axioms run_mono
#print axioms run_complete
#print axioms Exec.run_eventually

-- Tape
#print axioms replay_tapeD_withTape
#print axioms Exec.rand_iff

-- Triple
#print axioms Triple.seq
#print axioms Triple.respec
#print axioms Triple.whileNZ_measure
#print axioms Triple.frame_reg
#print axioms TimeTriple.whileNZ_measure
#print axioms TimeTriple.and_space
#print axioms TripleD.seq
#print axioms TripleD.whileNZ_measure
#print axioms TripleD.of_run
#print axioms TripleD.run

-- Liveness
#print axioms Stmt.Straight.writesTotal_le_staticTime_unit
#print axioms Exec.straight_total_footprint_le

-- Impl
#print axioms trace_append
#print axioms trace_comap
#print axioms trace_toImpl
#print axioms trace_toImpl_eq_one_iff
#print axioms kraft_bounded
#print axioms kraft

-- WP
#print axioms wpT_one_le_one
#print axioms wp_ind_compl_eq_zero
#print axioms wpT_seq
#print axioms wpT_tsum
#print axioms wpT_query
#print axioms wp_query
#print axioms wpT_ifNZ_true
#print axioms wpT_of_trace_eq_one
#print axioms wpT_withCostModel
#print axioms res_of_run
#print axioms wpT_of_run_cert
#print axioms wpT_of_run
#print axioms runTimePMF_expect

-- ProbTriple
#print axioms ProbTripleE.iff_probTriple
#print axioms ProbTripleE.seq
#print axioms ProbTriple.conseq
#print axioms ProbTriple.seq
#print axioms ProbTriple.ifNZ
#print axioms ProbTriple.query
#print axioms ProbTriple.of_triple
#print axioms ProbTriple.of_tripleD
#print axioms ProbTriple.frame_reg
#print axioms ProbTriple.frame_buf
#print axioms ProbTriple.runTimePMF_top
#print axioms ProbTriple.runTime_expect_le

-- Uniform
#print axioms trace_uniform
#print axioms uniformImpl_lossless
#print axioms ProbTriple.uniformCursor_abstract
#print axioms wp_rand
#print axioms ProbTriple.rand

-- Lift
#print axioms Embed.trace_map
#print axioms wp_embed
#print axioms ProbTripleE.lift
#print axioms ProbTriple.lift
#print axioms ProbTriple.lift_frame
#print axioms ProbTriple.mapO_iff
#print axioms TripleD.lift
#print axioms ProbTriple.frame_inl
#print axioms ProbTriple.frame_inr
#print axioms ProbTriple.abstract

-- RO
#print axioms lazyRO_lossless
#print axioms lazyRO_consistent
#print axioms lazyRO_hash_extends
#print axioms lazyRO_program_consistent
#print axioms realHash_lossless
#print axioms realHash_consistent
#print axioms lazyROD_hash_repeat
#print axioms lazyROD_trace_ne_zero

-- Loop
#print axioms Exec.whileNZ_iff
#print axioms wp_while
#print axioms wp_whileNZ_eq_iSup
#print axioms ProbTripleE.whileNZ_time
#print axioms ProbTripleE.whileNZ_mass
#print axioms ProbTripleE.whileNZ
#print axioms ProbTriple.whileNZ_measure
#print axioms ProbTriple.whileNZ_geom

-- Retry
#print axioms retryZero_spec
#print axioms retryZero_spec_cursor
#print axioms retryZero_almostSure
#print axioms retryZero_timeProb
#print axioms retryZero_expect
#print axioms retryZero_timePMF_expect
#print axioms run_retryZero_no_zero
#print axioms retryZero_tapeD
#print axioms retryZero_tapeD_inv
#print axioms retry_then_sample
#print axioms retry_then_sample_uniform

-- Count
#print axioms Exec.queries_le_time
#print axioms ProbTriple.expected_length_le
#print axioms ProbTriple.expected_queries_le

-- Spec
#print axioms wp_ind_and_eq_one
#print axioms ProbTimeTriple.and_space
#print axioms ProbTimeTriple.of_timeTriple
#print axioms ProbSpaceTriple.of_spaceTriple
#print axioms Spec.Holds.probTriple

-- CaliperExamples/ROReuse
#print axioms CaliperExamples.ROReuse.frame_unwritten
#print axioms CaliperExamples.ROReuse.ghost
#print axioms CaliperExamples.ROReuse.sample2_spec
#print axioms CaliperExamples.ROReuse.mix_spec
#print axioms CaliperExamples.ROReuse.game_spec
#print axioms CaliperExamples.ROReuse.game_spec_empty
#print axioms CaliperExamples.ROReuse.game_param
#print axioms CaliperExamples.ROReuse.game_spec_of_param
#print axioms CaliperExamples.ROReuse.game_spec_realHash
#print axioms CaliperExamples.ROReuse.sample2_spec_three
#print axioms CaliperExamples.ROReuse.game_spec_three

-- Caliper/Link
#print axioms Stmt.subst_subst
#print axioms Stmt.subst_unroll
#print axioms Exec.transfer
#print axioms Exec.subst_sim_track
#print axioms Stmt.Bound.subst
#print axioms Implements.pass
#print axioms Implements.sum_pass
#print axioms wpT_query_callExp
#print axioms Implements.coupled
#print axioms ProbTriple.subst'
#print axioms ProbTriple.subst
#print axioms ProbTriple.link
#print axioms trace_record
#print axioms wpT_record
#print axioms Stmt.AdvContract.probTriple_record
#print axioms HandlerTracks.of_dist
#print axioms Exec.agree_of_answers

-- CaliperExamples/Rewind
#print axioms CaliperExamples.Rewind.logH_implements
#print axioms CaliperExamples.Rewind.replayH_implements
#print axioms CaliperExamples.Rewind.forkE_bound
#print axioms CaliperExamples.Rewind.forkE_spec
#print axioms CaliperExamples.Rewind.toyA_contract
#print axioms CaliperExamples.Rewind.toyA_forkE_spec
#print axioms CaliperExamples.Rewind.replay_fork_point
#print axioms CaliperExamples.Rewind.forkE_forks
#print axioms CaliperExamples.Rewind.forkE_dist
#print axioms CaliperExamples.Rewind.toyA_fork_collision
#print axioms CaliperExamples.Rewind.noForkE_toyA_agree

-- CaliperExamples/Linking
#print axioms CaliperExamples.Linking.saltH_implements
#print axioms CaliperExamples.Linking.mixC_spec
#print axioms CaliperExamples.Linking.mixC_link_spec

-- Every theorem of the libraries
#audit_axioms
