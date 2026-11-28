import CaliperOracle.Syntax
import CaliperOracle.Exec
import CaliperOracle.Trace
import CaliperOracle.WP
import CaliperOracle.Logic
import CaliperOracle.Interp
import CaliperOracle.Tape
import CaliperOracle.TapeAdequacy
import CaliperOracle.Lift
import CaliperOracle.RO
import CaliperOracle.Loop
import CaliperOracle.Retry
import CaliperOracle.Count
import CaliperOracle.Examples.ROReuse

/-!
# CaliperOracle: oracle-parametric Caliper (prototype, `feat/oracles`)

A separate library target the `Caliper` library does not import: `lake build Caliper`
never builds it, and no module under `Caliper/` is edited. The design of record is
`docs/design/oracles.md` (oracle-design panel); the old and new machines are to be connected
only by adequacy theorems.

* `CaliperOracle/Syntax.lean`: interfaces `OSpec ι`, statements `Stmt ι w` with `query`
  in place of `rand`, port renaming `mapO`, the decidable static checks (`UsesOnly`,
  `WellArity`, `Writes`, `Touches`, `Straight`), per-port cost tables `OCost ι` with the
  per-port `Admissible` and the interface-level `AdmissibleFor` (cost honesty for the
  words a call moves), and the tape port (`TapeOp`, `tapeSpec`, `HasTape`, `Stmt.rand`).
* `CaliperOracle/Exec.lean`: the machine state without the tape cursor, transcripts, the
  spec-indexed big-step judgment `Exec S C` with the arity premises, and its metatheory:
  determinism given the transcript, prefix uniqueness, coherence, cost-model
  independence, renaming, Caliper's cost, memory and frame lemmas, and the cost-honesty
  bound `Exec.words_le_time` (oracle traffic at most `k · time` under `HonestFor S k`).
* `CaliperOracle/Trace.lean`: implementations `Impl ι σ w` (stateful, PMF-valued, `none` =
  abort), deterministic `DImpl`, `Impl.Lossless`, `Impl.comap`/`Impl.sum`, transcript
  weights `trace` with the chain rule `trace_append`, the 0/1 law for deterministic
  implementations (`trace_toImpl`), and the Kraft inequality for oracle strategies (`kraft`).
* `CaliperOracle/WP.lean`: the unique outcome `res` of a transcript, the terminating-run
  expectation `wpT` (transcript-aware) and `wp`, linearity, Kraft (`wpT_one_le_one`), the
  exact sequencing law `wpT_seq`, branching, the query law, deterministic collapse
  (`wpT_of_trace_eq_one`), and cost-model independence (`wpT_withCostModel`).
* `CaliperOracle/Logic.lean`: `Triple`, `TripleD`, `ProbTriple`, `ProbTripleE` and their
  rules: consequence, sequencing, branching (`ProbTriple`), the query rule, skip, the
  frame rules (`frame_post`, `frame_reg`, `frame_buf`, for `Triple` and `ProbTriple`),
  `of_triple`, `of_tripleD`, `ProbTripleE.iff_probTriple`. `D` and `M` bound machine
  memory only.
* `CaliperOracle/Interp.lean`: the executable fuel-based interpreter `run` against a
  deterministic implementation, recording the transcript, with `run_sound`, `run_mono` and
  `run_complete`, and `decide` demos.
* `CaliperOracle/Tape.lean`: the tape as one instance (`uniformImpl`, `uniformCursor`,
  `tapeD`, `trace_uniform`), translation of old programs (`ofOld`), fixed-tape adequacy in
  both directions (`fixedTape_adequacy`, `run_adequacy`), and legacy deterministic code in
  any oracle world (`Stmt.legacy`, `Triple.of_legacy`).
* `CaliperOracle/TapeAdequacy.lean`: the probabilistic bridge to the old tape measure
  (`uniform_adequacy`, `ProbTriple.of_legacy`, `ProbTriple.to_legacy`).
* `CaliperOracle/Lift.lean`: sub-oracle embeddings `Embed` (`refl`, `inl`, `inr`, `trans`,
  `ofEmpty`, `comap`), `Embed.trace_map`, `wp_embed`, the transfer theorems
  `ProbTriple.lift`, `Triple.lift`, `TripleD.lift`, and data refinement
  `ProbTriple.abstract`.
* `CaliperOracle/RO.lean`: the lazily sampled programmable random oracle `lazyRO` with
  losslessness and consistency, a real hash `realHash`, and the seeded executable `lazyROD`.
* `CaliperOracle/Loop.lean`: the loop unfolding law, the truncation lemma, the Park loop
  rule `ProbTripleE.whileNZ` with derived almost-sure termination, `whileNZ_measure`,
  `whileNZ_geom`.
* `CaliperOracle/Retry.lean`: `Caliper.retryZero` re-proved with the Park rule against the
  tape instance `uniformImpl` (`Retry.retryZero_spec'`), shown to be the statement of
  `retryZero_spec_of_legacy` at old cost tables, and Composition's `retry_then_sample`
  and the post-retry uniformity example re-proved.
* `CaliperOracle/Count.lean`: query counts `queries o τ` and expected call counts from a
  time bound, expected oracle traffic under `HonestFor` (`ProbTriple.expected_words_le`),
  and oracle-held memory: `Impl.SizeBounded`, `trace_size_le`, the expected footprint
  (`wpT_size_le`, `wpT_size_le_queries`, `ProbTriple.expected_size_le`) and growth-0
  ports (`ProbTriple.size_le_of_growth_zero`).
* `CaliperOracle/Examples/ROReuse.lean`: the worked R5 example (§10): a tape subroutine, a
  legacy main-library routine and the RO consistency spec reused in a game over
  `TapeOp ⊕ ROIdx` (`game_spec`), a parametric variant for the lazy RO and a real hash, and
  reuse in a three-oracle world through `Embed.trans`.

`CaliperOracle/Test/Axioms.lean` (not imported here; `lake build CaliperOracle.Test.Axioms`)
prints the axioms of the headline theorems.

No module of this library contains `sorry`.

## Not yet implemented

Design items of `docs/design/oracles.md` that this prototype does not contain:

* Step 13 (`Rules.lean`): `ProbTriple.of_countable_cases` over transcript classes, the
  worst-case-over-answers judgment `UTriple` and `ProbTriple.of_uniform`.
* The rest of the deterministic `Triple` rule set (§11 Phase 1): branching, `whileNZ`
  rules, `whileNZ_measure`, Time/SpaceTriple. Only consequence, skip, sequencing, the frame
  rules and `Triple.lift` are proved for the oracle `Triple`; deterministic loops enter
  through `Triple.of_legacy` or the probabilistic loop rules.
* Step 15 (instances): concrete group, GGM (Maurer, Shoup), keyed AES, ideal cipher,
  rewindable adversary with the relay pattern, the forkable RO (G12), the eager RO with the
  initial-distribution judgment `ProbTripleInit`/`wpInit` and `lazy_eager` (G11).
* §5 item 5: no theorem or example lifts generic `[HasTape ι]` code through an `Embed`
  with `e = fun _ => HasTape.tape`.
* Oracle memory is measured (Count.lean) but there is no combined machine-plus-oracle
  memory judgment (§13 question 2): `ProbTriple`'s `D` and `M` are machine memory.
* Step 16: `docs/07-oracles.md`.
-/
