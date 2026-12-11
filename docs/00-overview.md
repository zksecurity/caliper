# Caliper

Caliper is a Lean DSL for proving concrete running-time and memory bounds.
Programs use fixed-width words, statically named registers, and independent buffers.
The instruction set is designed around unit-cost operations;
acquiring buffer words is charged per word, and buffers are zero-initialised arrays whose length is their only size.
Programs call oracles: the `query` instruction calls a port of an oracle interface at a price of one unit, and randomness is the tape oracle.
It can serve as a compilation target for languages that need certified resource bounds, e.g. witness-generation IRs.

## Documentation

We start with the machine and its resource bounds, then write programs and state what those bounds mean for a real CPU.

1. [Machine Model](01-machine-model.md): words, instructions, states, and execution costs.
2. [Memory](02-memory.md): time and space specifications, buffer memory, and register liveness.
3. [Programming](03-programming.md): builders, proofs, and the reference interpreter.
4. [Compilation](04-compilation.md): the contract between abstract costs and a 64-bit CPU.
5. [Limitations](05-limitations.md): what is proved, what is assumed, and what remains to be done.
6. [Randomness](06-randomness.md): the tape port, expected time, and sequential composition.
7. [Oracles](07-oracles.md): oracle interfaces, stateful randomized implementations, reuse across oracle worlds, the tape as one instance, and linking Caliper code in for an oracle (adversaries as code, rewinding).

## Files

| File | Contents |
|---|---|
| [Core.lean](../Caliper/Core.lean) | Oracle interfaces (`OSpec`), oracle-parametric syntax (`Stmt ι w`, `query`, renaming `mapO`, arity checks `WellArity`), the tape port (`TapeOp`, `HasTape`, `Stmt.rand`), cost models (`CostModel`, `CostModel.Admissible`; a call costs 1), transcripts and the big-step cost semantics (`Exec S C`), determinism given the transcript, framing (`Writes`/`Touches`), the unit-time theorems, the partial static clock (`staticTime?`), peak memory ≤ running time (`Exec.peak_le_time`), queries ≤ time (`Exec.length_le_time`), absolute live memory (`State.liveMem`), deterministic implementations (`DImpl`, `replay`), reference interpreter (`run`) with soundness and completeness |
| [Render.lean](../Caliper/Render.lean) | Pretty-printer: `Stmt.render`/`Stmt.renderString` emit the `mem.`-qualified assembly dialect used for the listings in the programming chapter |
| [Tape.lean](../Caliper/Tape.lean) | Fixed tapes as the deterministic implementation `tapeD` (the cursor is its hidden state), replay locality, the draw rule `Exec.rand`, and query-free transfer between interfaces |
| [PMF.lean](../Caliper/PMF.lean) | Generic PMF expectation |
| [Impl.lean](../Caliper/Impl.lean) | Probabilistic implementations (`Impl`), losslessness, transcript weights `trace` with the chain rule, the 0/1 law for deterministic implementations, and the Kraft inequality |
| [WP.lean](../Caliper/WP.lean) | The terminating-run expectation `wpT`/`wp`: linearity, Kraft, exact sequencing, branching, the query law, deterministic collapse, interpreter certificates, cost-model independence, and the runtime law `runTimePMF` |
| [ProbTriple.lean](../Caliper/ProbTriple.lean) | Almost-sure resource specifications (`ProbTriple`, `ProbTripleE`): consequence, sequencing, branching, the query rule, frame rules, deterministic callee reuse (`of_triple`, `of_tripleD`) |
| [Spec.lean](../Caliper/Spec.lean) | The verifier's runtime and memory specification `Spec` (interface, implementation, cost model, inputs, pre/post, selected time and memory bounds), `Spec.Holds`, the two halves of `ProbTriple` (`ProbTimeTriple`, `ProbSpaceTriple`) with their recombination (`Spec.Holds.probTriple`) and the bridges from `TimeTriple`/`SpaceTriple` |
| [Uniform.lean](../Caliper/Uniform.lean) | The uniform word law `uniformPMF`, the tape samplers `uniformImpl`/`uniformCursor`, and the draw rule `ProbTriple.rand` |
| [Lift.lean](../Caliper/Lift.lean) | Sub-oracle embeddings (`Embed`), spec transfer between oracle worlds (`ProbTriple.lift`, `TripleD.lift`), and data refinement (`ProbTriple.abstract`) |
| [Loop.lean](../Caliper/Loop.lean) | Loop unfolding and truncation, the Park loop rule `ProbTripleE.whileNZ`, `whileNZ_measure`, `whileNZ_geom` |
| [RO.lean](../CaliperExamples/RO.lean) | The lazily sampled programmable random oracle `lazyRO`, a real hash `realHash`, and the seeded executable `lazyROD` |
| [Geometric.lean](../Caliper/Geometric.lean), [Retry.lean](../Caliper/Retry.lean) | Unbounded retry, the exact geometric runtime law, almost-sure termination, exact expected time, and exact runs on fixed tapes |
| [Count.lean](../Caliper/Count.lean) | Query counts and expected call counts from a time bound |
| [Link.lean](../Caliper/Link.lean) | Linking: handlers substituting Caliper code for an oracle port (`Stmt.subst`, `Stmt.link`), footprints, `HandlerSafe`/`Implements`, the coupling `Implements.coupled`, spec and time transfer (`ProbTriple.subst`, `ProbTriple.link`, `Implements.sum_pass`), answer logs (`Impl.record`), adversary contracts (`Stmt.AdvContract`) |
| [Triple.lean](../Caliper/Triple.lean) | Upper-bound Hoare triples for query-free code (`Triple`), one rule per instruction, `seq`/`conseq`/`ifNZ`, the measure-indexed loop rule `whileNZ_measure`, frame rules; time-only and space-only judgments (`TimeTriple`/`SpaceTriple`) with their own structural rules, instructions via `Triple.time`/`Triple.space`, recombinable via determinism (`TimeTriple.and_space`); triples against a deterministic implementation (`TripleD`, with `TripleD.query` and the fixed-tape `TripleD.rand`) |
| [Builder.lean](../Caliper/Builder.lean) | Surface syntax: builder monad with fresh register/buffer naming, expression compiler (`Exp`), structured `if_`/`while_`, typed buffer handles (`Buf`), product types (`PairR`, `PairBuf`) |
| [Examples.lean](../Caliper/Examples.lean) | Worked examples with full proofs, builder ↔ core checks, interpreter demos |
| [Corpus](../Caliper/Corpus.lean) | Deterministic programs (memory, arithmetic, sorting) exported as differential test vectors |
| [Liveness.lean](../Caliper/Liveness.lean) | Backward liveness analysis (`Stmt.liveBefore`), inferred peak register pressure (`Stmt.regPeak`/`Stmt.regPeak₀`), the live-ins + writes bound, the combined buffers-plus-registers working-space judgment (`SpaceBound`), and `Exec.straight_space_le` |
| [W64.lean](../Caliper/W64.lean) | Fixed 64-bit surface: namespace `Caliper64` of reducible `abbrev`s pinning `w := 64`, with the tape world `TapeOp` as the default port type |

The `CaliperExamples` library ([CaliperExamples.lean](../CaliperExamples.lean)) holds runnable examples: fixed-tape replay, distributions, retry, composition, oracle reuse across worlds (`ROReuse`), the interpreter against stateful oracles, linking a sum world (`Linking`) and a rewinding extractor around arbitrary adversary code (`Rewind`). The test-only `CaliperTest` library holds the RV64 lowering, the differential-vector exporter and the axiom audit (`CaliperTest/Axioms.lean`), which fails the build if any theorem depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The opt-in `CaliperConcrete` library, outside the default targets and not imported by the others, claims that a program meeting a `Spec` was written out in the build and can be read back (`ConcreteRuntime`, on the Concrete library, a Lake dependency): see [Concrete runtime claims](concrete-programs.md).

## Scope

This repository contains the machine: syntax, cost semantics, program logic, builder surface, renderer, and the fixed 64-bit surface `Caliper64`.
Layers built on top of it, such as a compiler targeting the machine or a gadget library, live in the projects that depend on this one; claims about those layers are stated and proved there, not here.
