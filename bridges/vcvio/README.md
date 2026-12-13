# CaliperVCVio

The bridge between Caliper's oracle machine and [VCVio](https://github.com/dtumad/VCV-io).
A user defines an oracle **once**, as a VCVio handler (VCVio's own `randomOracle`,
`cachingOracle`, a signing oracle, or a user `QueryImpl`), and uses it both in Caliper
running-time proofs (`ProbTriple`) and in VCVio probability and query-bound statements about
the same Caliper program. The two are connected by an adequacy theorem.

Caliper's core does not depend on VCVio and is not changed by this package. The bridge adds no
oracle to Caliper: Caliper ships only the tape, and the tape is identified with VCVio's uniform
sampler (`Tape.lean`).

## Package and pins

A separate Lake package, following VCVio's own `Interop/` packaging:

| Dependency | How | Pin |
|---|---|---|
| Caliper | `require caliper from "../.."` | the enclosing checkout |
| VCVio | `require VCVio from git "https://github.com/dtumad/VCV-io"` | `779c38122cf85b638983eb1c5b6770a5d42c512a` |
| Mathlib | `require mathlib from git … @ "v4.36.0"`, declared **last** | tag `v4.36.0` = `fc4f59e`, Caliper's pin |
| Lean | `lean-toolchain` | `leanprover/lean4:v4.36.0` |

- `packagesDir := "../../.lake/packages"`: the bridge shares Caliper's dependency directory,
  so it reuses Caliper's Mathlib checkout and build (VCVio's `Interop` does the same with
  `packagesDir = "../.lake/packages"`). VCVio, PolyFun, QuantumFoundations and cslib are added
  to that directory; Caliper's own manifest does not list them and ignores them.
- `lake update` resolves **one** Mathlib, `fc4f59e`, for Caliper, VCVio and the bridge; every
  shared package has the same revision (`lake-manifest.json`).
- Mathlib is declared last because Lake resolves dependencies in reverse order: the bridge's
  tag pin stays authoritative over the inherited ones.

Build (Lake on v4.36 has no `-j`; cap the job pool with `LEAN_NUM_THREADS`):

```bash
cd bridges/vcvio
LEAN_NUM_THREADS=4 lake build      # CaliperVCVio and the axiom audit CaliperVCVioTest
```

The build checks the deterministic parts of four runs of Caliper code inside VCVio against
VCVio's random oracle with `#guard_msgs` (two from the worked example `Example`, two from
`CaliperVCVioExamples/RandomOracle`), prints their random parts, and runs the axiom audit.

## Layout

| Module | Content |
|---|---|
| `Spec` | `S.toSpec w`, `rawSpec`, `implEquivRaw` (Caliper `Impl` = VCVio `QueryImpl`, `rfl`), `Impl.toQueryImpl`, `toPMF` (measure-free fold of `ProbComp`), `ofHandler`, `ofHandler'`, `toPMF_simulateQ` |
| `Denote` | `denote S C fuel B c s : OptionT (OracleComp (S.toSpec w)) (Transcript × Outcome)`: the clocked, fuelled denotation; every call costs exactly `1`. It is `denoteWith` (call sites given as a parameter) at the query arm `queryArm` |
| `Walk` | the replay handler; `walk_denote_iff` (walking the denotation = Caliper's `run` against the replay `DImpl`, within the clock); soundness, completeness, monotonicity; `run_complete_fuel` |
| `Adequacy` | `law_eq_tsum_trace`, `adequacy`, `adequacy_fuel`, `denoteLaw_mono`, Markov truncation |
| `EvalDist` | `evalDist_eq_toPMF`, `adequacy_evalDist(_fuel)`, `runOpt` (failure as VCVio `OptionT`), `getD` soundness, support glue |
| `Bounds`, `OracleBounds` | `IsTotalQueryBound` from the clock; tight per-oracle `IsQueryBoundP` from Caliper's exact call counts |
| `Word` | `WordIface` (typed oracle ↔ word interface), `Codec`, `simulateQ_impl` (commuting square), `decode` and its query bounds, `WordIface.sum` |
| `Lift` | `SubSpec`s of interfaces, `Embed.toRaw_step`, `denote_mapO` (`Stmt.mapO` = `liftComp`), `sumWords`, `ofHandler_sumWords` (`Impl.sum` = `parallelStateT`) |
| `Tape` | the tape oracle = `$ᵗ BitVec w` as a `StateT Unit` handler |
| `Link` | `denote_subst`, `denote_link`, `denote_subst_factor` (with non-vacuity witnesses): the denotation of linked code |
| `Fork` | instances for the fork lemmas, `seededForkRaw`, `wp_seededFork_le_seededForkRaw`, `ForkAdequacy` (a named proposition, not proved) |
| `Example` | the worked example |
| `CaliperVCVioExamples/RandomOracle` | A Caliper program against VCVio's `randomOracle`: the one-call law `roImpl_apply`, the query rule `ro_query`, `prog_consistent` (same pair twice, equal answers a.s.), `collide_prob` (distinct fresh pairs collide with probability exactly `2^-w`), their VCVio forms `prog_consistent_pr`/`collide_prob_pr`, reuse next to a second oracle (`prog_consistent_game`), and runs |
| `CaliperVCVioExamples/Collision` | Collision resistance from time alone, for any Caliper program whose only oracle is the random oracle (`Stmt Unit w`, from any initial state, under any cost model; coins can be supplied in the initial state, a tape oracle next to the oracle is out of scope): `clock_coll_le` (finishing within time `B` with a collision in the table has probability at most `B(B-1)/2^(w+1)`, a joint event), worst-case (`coll_le_of_time`) and expected-time (`coll_le_of_probTriple`, Markov) forms, and the collision-finding game (`game_le_of_time`, `game_le_of_probTriple`). No query bound is assumed |
| `CaliperVCVioTest/Axioms` | `#print axioms` of the headline theorems, and a scan of every theorem and definition of the bridge and its examples |

## What is proved

Everything below is proved, and uses only `propext`, `Classical.choice` and `Quot.sound`
(checked by `CaliperVCVioTest/Axioms.lean`, which scans every theorem and definition of the
bridge and its examples and prints the counts; CI builds it with `--wfail`).

**Adequacy** (`Adequacy.lean`, `EvalDist.lean`), for every implementation (arbitrary PMF,
stateful, aborting):

```lean
theorem adequacy (I : Impl ι σ w) (B : ℕ) (c : Stmt ι w) (s : State w) (σ₀ : σ) (f) :
    wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') = ⨆ n, denoteLaw S C I n B c s σ₀ f
theorem adequacy_fuel (hbr : 1 ≤ C.branch) (B c s) : ∃ n₀, ∀ n ≥ n₀, ∀ {σ} (I : Impl ι σ w) σ₀ f,
    denoteLaw S C I n B c s σ₀ f = wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ')
                                                     -- n₀ = depth c + B + 1
theorem denoteLaw_mono : Monotone fun n => denoteLaw S C I n B c s σ₀ f
theorem evalDist_eq_toPMF [MeasurableSpace α] [DiscreteMeasurableSpace α] (mx : ProbComp α) :
    𝒟[mx] = (toPMF mx).toMeasure
theorem adequacy_evalDist (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) … :
    wpT S (ofHandler S h) C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') =
      ⨆ n, ∫⁻ x, obs f x ∂𝒟[runVCV S h (denote S C n B c s) σ₀]
```

- `denoteLaw` is the law of `simulateQ (I.toQueryImpl S) (denote …)`. The proof walks the
  free-monad tree along Caliper transcripts (`law_eq_tsum_trace`, a general fact about
  `simulateQ` and `trace`), and identifies the walk of the denotation with Caliper's own
  interpreter `run` against a replay implementation (`walk_denote_iff`), so soundness,
  completeness and monotonicity come from `run_sound`, `run_complete`, `run_mono`.
- `toPMF_simulateQ`: simulating any VCVio computation against `h` is simulating it against
  `ofHandler S h` (the same oracle, two readings).
- Markov truncation: `ProbTriple.clock_mass`, `ProbTriple.denote_success` and its finite-fuel
  form `ProbTriple.denote_success_fuel` (under an expected-time `ProbTriple` the clock-`B`
  denotation succeeds with probability `≥ 1 - T/(B+1)`), and `denoteLaw_eq_wpT_of_time_le`
  (under a worst-case bound the clock is invisible).
- In VCVio's own event notation: `prEvent_eq_tsum` (`Pr{let x ← mx}[p x]` is a `tsum` against
  `toPMF mx`), `prEvent_success` (`Pr{…}[Succeeds P x]` of the clock-`B` run under a handler `h`
  is Caliper's clocked `wpT` against `ofHandler S h`), and `ProbTriple.prEvent_success` (a
  Caliper expected-time `ProbTriple` gives `1 - T/(B+1) ≤ Pr{…}[success]`).
- Advantage transfer (critique 5): `adequacy_evalDist_of_time_le`. A reduction re-simulates the
  adversary's oracles, so the adversary's time bound must hold for every handler it plugs in. A
  worst-case `Exec` bound is a fact about the program alone, and gives, uniformly in the VCVio
  handler `h`, `∫⁻ obs f ∂𝒟[runVCV S h (denote S C n B c s) σ₀] = wpT S (ofHandler S h) C c s σ₀ f`.
  An expected-time `ProbTriple` is per implementation: it must be proved for every handler meeting
  the reduction's contract, then `ProbTriple.prEvent_success` applies to each.
- Failure on the VCVio side: `runOpt` merges oracle aborts and program faults into VCVio's
  `OptionT` failure (`lintegral_runOpt` for its `.run`, `lintegral_evalDist_runOpt` for
  PolyFun's successful-output semantics `𝒟[runOpt …]` of `OptionT ProbComp`); reading a result with `getD default` is sound only if
  `default` loses (`lintegral_getD_eq`).

**Query bounds for free** (`Bounds.lean`, `OracleBounds.lean`). Every call costs exactly `1`, with
no per-oracle prices:
- `denote_isTotalQueryBound`: every path of the clock-`B` denotation makes at most `B` calls, for
  every cost table, with no hypothesis.
- `denote_isQueryBoundP_oracle`: if every partial run (`Reaches`) and every complete run (`Exec`)
  makes at most `K` calls to oracle `o` (Caliper's exact count `queries o τ`), every path of the
  denotation, successful or failing, makes at most `K` calls to `o`: VCVio's per-oracle budget
  `IsQueryBoundP (·.1 = o) K`.
- `WordIface.typed_denote_isTotalQueryBound`, `WordIface.decode_denote_isTotalQueryBound`: the
  typed VCVio adversary inherits the bound. `WordIface.adequacy_typed` gives the law of the same
  typed computation `W.typed (denote …)` under the typed handler, so a VCVio reduction gets the
  query bound and the probability statement on one computation. Per-oracle bounds exist at word
  level only (`denote_isQueryBoundP_oracle`); there is no typed per-index bound yet.

**Typed oracles, lifting, sums** (`Word.lean`, `Lift.lean`): `WordIface.simulateQ_impl` (the
commuting square), `denote_mapO` (`Stmt.mapO` is `liftComp` along a lawful `SubSpec`),
`ofHandler_sumWords` (`Impl.sum` is `parallelStateT`), `Embed.toRaw_step`, `WordIface.sum`,
`toImpl_liftOpt_lossless`, `ofHandler'_lossless`, `ofHandler_support` (a positive-probability
Caliper answer lies in VCVio's support: Caliper answer support ⊆ VCVio support). `parse` need
not be canonical; a word-level event about distinct inputs needs a canonical parser (see
`Word.lean`); the shipped codecs are bijective. Word interfaces are inhabited: `WordIface.single` from two `Codec`s, and
`Example.gameW := compW.sum counterW`.

**The tape** (`Tape.lean`): `toPMF ($ᵗ BitVec w) = uniformPMF w`; on well-formed calls
`ofHandler' tapeSpec tapeHandler = uniformImpl`; every `wpT` and every `ProbTriple` transfers
(`wpT_tapeHandler`, `ProbTriple.tapeHandler_iff`); `unifSpec ⊂ₒ unifSpec + S.toSpec w`, lawfully.

**Linking** (`Link.lean`): `denote_subst` (the denotation of substituted code is the original
tree with each call site denoted by the handler code, on the same clock: handler instructions
are charged), `denote_link` (sum worlds), `denote_subst_factor` (a functional handler is
substituted for `ask`: the `simulateQ` shape). Its factorization hypothesis is required only at
positive fuel and at well-formed call sites of a `WellArity` program (`denoteWith_congr`: those
are the only places `denoteWith` consults a call site), and it is met by the pass handler
(`denote_subst_factor_pass`) and by a renaming handler (`renameHandler_factor`,
`denote_subst_factor_rename`). A handler with scratch registers does not factor (it writes more
than the destinations); for it, `denote_subst` is the statement.

**Worked example** (`Example.lean`): VCVio's `randomOracle` on a compression spec is the oracle.
`prog_spec` is a Caliper `ProbTriple` (time `2`) against `compW.toImpl (liftOpt ro)`;
`prog_success` / `prog_success_pr` are VCVio statements (`𝒟`-mass one, and
`Pr{let x ← progRun n 2 cache}[Succeeds … x] = 1`, of success of the clock-`2` denotation under
the same handler), derived from `prog_spec`'s mass and the static time of the straight-line
program; `prog_success_markov` derives `1 - 2/(B+1) ≤ Pr{…}[success]` for every clock `B` from
`prog_spec`'s expected-time bound alone (`ProbTriple.prEvent_success`); `prog_queryBound` is the
VCVio query bound. A user counter oracle next to the random oracle: `world_eq`
(`ofHandler (sumWords …) = roImpl.sum counterImpl`) and an `#eval` of the game inside VCVio.

## What is stated but not proved

- `ForkAdequacy` (`Fork.lean`) is a `Prop`, not a theorem, so nothing in the bridge rests on it
  and the axiom audit has no exceptions. It says that, under its side conditions
  `ForkAdequacy.Hyps` (a premise of the `Prop`), the two-stage rewinding experiment whose
  law Caliper's extractor has (`CaliperExamples.Rewind.forkE_dist`) equals the `𝒟`-expectation
  of VCVio's unfiltered seeded fork (`seededForkRaw`) of the adversary's clocked denotation, for
  interfaces whose oracles take no argument words and answer one word (the relay pattern). The
  example's `advSpec 0` qualifies; its `toyA` hashes a register, so it does not. The proof plan
  is in the docstring. It works on successful transcripts only, because the worst-case time
  hypothesis bounds terminating runs and says nothing about runs that never finish.
- Proved alongside it: `wp_seededFork_le_seededForkRaw` (and its `𝒟` form). For every
  nonnegative observable, `seededFork`'s success expectation is at most the raw fork's with the
  same observable. Transferring VCVio's forking lower bound (`le_prEvent_isSome_seededFork_sq`,
  about `isSome` of the filtered fork) to the Caliper experiment needs, besides a proof of
  `ForkAdequacy`, a classifier that returns `none` on a failed denotation, so that an accepted
  pair has two successful runs. With the observable `forkObs 1` the chain bounds only the
  probability that both runs succeed: the observable sees final outcomes, not transcripts, so a
  bound carrying forking information needs an adversary that records the fork-oracle answer in its
  final state (the relay pattern) and a lemma tying that value to the seed.

## Notes and risks

- **Library names.** Caliper's examples library is `CaliperExamples`, not `Examples`, because
  VCVio also has a library named `Examples`; a package requiring both could not import Caliper's
  examples under that name. `ForkAdequacy` is stated for the generic two-stage experiment; its
  instantiation at `CaliperExamples.Rewind.forkE` waits on its proof.
- **Semantic styles.** VCVio is Measure-valued and forbids PMF; Caliper is PMF/`tsum`. The single
  crossing point is `evalDist_eq_toPMF`. `evalDist`/`EvalDistSemantics` come from PolyFun, so a
  change in PolyFun's measure semantics moves only that lemma, provided `evalDist_pure`,
  `evalDist_bind_of_discrete` and `evalDist_liftM_query_uniform` keep their statements.
- **VCVio churn.** The bridge uses VCVio's stable core: `OracleSpec.ofFn`, `simulateQ` and its
  simp lemmas, `OracleComp.inductionOn`, `SubSpec`/`liftComp`, `IsTotalQueryBound`/
  `IsQueryBoundP`, `parallelStateT`, `randomOracle`, `seededOracle`/`generateSeed`, the
  quantitative `wp` of `OracleComp.ProgramLogic` (`wp_bind`, `wp_mono`, `wp_eq_lintegral`),
  `prEvent`/`Pr{…}[…]`, `mem_support_bind_iff`.
- **Instances.** On the fork spec `unifSpec + S.toSpec w` the bridge declares no range instances
  of its own (VCVio's sum instances apply), and its answer measure is VCVio's
  `UniformAnswerMeasure.add` of `unifSpec`'s and `uniformAnswers`, so VCVio lemmas about sum
  specs see the same instance terms. `uniformAnswers` itself is a definition, not an instance:
  which answer measure a Caliper interface gets in `𝒟[·]` is the user's choice, as in VCVio.
- **Fuel and clock are artifacts** of the finite denotation: `adequacy` has a supremum over fuel
  (finite fuel `depth c + B + 1` suffices with a priced branch) and a clock indicator.
- `denote` is kept separate from Caliper's `run`; Caliper's interpreter is not refactored.
- Not done: connecting `denote` to VCVio's `OracleMachine.ImplementsWithin` (optional item).
