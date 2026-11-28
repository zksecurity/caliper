import CaliperOracle

/-!
# Axiom audit for the oracle prototype

Not imported by `CaliperOracle`; build it with `lake build CaliperOracle.Test.Axioms`.

Two checks:
1. `#print axioms` for the headline theorems of every module. The expected answer is a
   subset of `[propext, Classical.choice, Quot.sound]`.
2. `#audit_oracle_axioms`, which scans **every** theorem declared in a `CaliperOracle.*`
   module. It reports how many it checked and lists each one that depends on an axiom
   outside the standard three (`sorryAx` included). It logs an error if any does, so the
   build of this file fails on a regression.
-/

namespace Caliper.Oracle.Test

open Lean Elab Command

/-- Scan every theorem of the `CaliperOracle` library for non-standard axioms. -/
elab "#audit_oracle_axioms" : command => do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (name, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`CaliperOracle).isPrefixOf mod do continue
    if mod == `CaliperOracle.Test.Axioms then continue
    let .thmInfo _ := ci | continue
    checked := checked + 1
    let axs ← liftCoreM (collectAxioms name)
    let extra := axs.filter (fun a => !std.contains a)
    unless extra.isEmpty do bad := bad.push (name, extra)
  if bad.isEmpty then
    logInfo m!"checked {checked} CaliperOracle theorems: all depend only on propext, \
      Classical.choice, Quot.sound"
  else
    logError m!"checked {checked} CaliperOracle theorems; non-standard axioms in: {bad.toList}"

end Caliper.Oracle.Test

open Caliper.Oracle

-- Syntax
#print axioms OSpec.sum_comap_inl
#print axioms Stmt.mapO_comp
#print axioms Stmt.mapO_toEmpty
#print axioms Stmt.staticTime_mapO
#print axioms OCost.Admissible.admissibleFor
#print axioms OCost.not_honestFor_unit_of_unbounded

-- Exec
#print axioms Exec.deterministic
#print axioms Exec.prefix_unique
#print axioms Exec.coherent
#print axioms Exec.withCostModel
#print axioms Exec.transcript_nil_of_queryFree
#print axioms Exec.query_arity
#print axioms Exec.mapO
#print axioms Exec.of_mapO
#print axioms Exec.peak_le_time
#print axioms Exec.net_le_peak
#print axioms Exec.straight_time_eq
#print axioms Exec.frame_reg
#print axioms Exec.price_le_time
#print axioms Exec.words_le_time

-- Trace
#print axioms trace_append
#print axioms trace_comap
#print axioms trace_toImpl
#print axioms kraft_bounded
#print axioms kraft

-- WP
#print axioms wpT_one_le_one
#print axioms wp_ind_compl_eq_zero
#print axioms wpT_seq
#print axioms wpT_query
#print axioms wp_query
#print axioms wpT_ifNZ_true
#print axioms wpT_of_trace_eq_one
#print axioms wpT_withCostModel

-- Logic
#print axioms Triple.seq
#print axioms TripleD.seq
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
#print axioms Triple.frame_reg

-- Interp
#print axioms run_sound
#print axioms run_mono
#print axioms run_complete
#print axioms wpT_of_run

-- Tape
#print axioms trace_uniform
#print axioms uniformImpl_lossless
#print axioms ProbTriple.uniformCursor_abstract
#print axioms fixedTape_adequacy
#print axioms run_adequacy
#print axioms Triple.of_legacy_tape
#print axioms Triple.of_legacy
#print axioms retryZero_replay_spec

-- TapeAdequacy
#print axioms uniform_adequacy
#print axioms ProbTriple.of_legacy
#print axioms ProbTriple.to_legacy
#print axioms retryZero_spec_of_legacy

-- Lift
#print axioms Embed.trace_map
#print axioms wp_embed
#print axioms ProbTripleE.lift
#print axioms ProbTriple.lift
#print axioms ProbTriple.lift_frame
#print axioms ProbTriple.mapO_iff
#print axioms Triple.lift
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
#print axioms Retry.retryZero_spec'
#print axioms Retry.retryZero_spec_ofCost
#print axioms Retry.retryZero_spec_cursor
#print axioms Retry.retry_then_sample
#print axioms Retry.retry_then_sample_uniform

-- Count
#print axioms Exec.queries_mul_price_le_time
#print axioms ProbTriple.expected_queries_le
#print axioms ProbTriple.expected_words_le
#print axioms trace_size_le
#print axioms wpT_size_le
#print axioms wpT_size_le_queries
#print axioms ProbTriple.expected_size_le
#print axioms ProbTriple.size_le_of_growth_zero

-- Examples/ROReuse
#print axioms ROReuse.frame_unwritten
#print axioms ROReuse.ghost
#print axioms ROReuse.sample2_spec
#print axioms ROReuse.mix_spec
#print axioms ROReuse.game_spec
#print axioms ROReuse.game_spec_empty
#print axioms ROReuse.game_param
#print axioms ROReuse.game_spec_of_param
#print axioms ROReuse.game_spec_realHash
#print axioms ROReuse.sample2_spec_three
#print axioms ROReuse.game_spec_three

-- Every theorem of the library
#audit_oracle_axioms
