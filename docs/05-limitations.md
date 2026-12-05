# Limitations

[Documentation](00-overview.md)

## What Is Not Proved

The theorems stop at the abstract machine.
Stated plainly:

- No verified backend exists.
  There is no verified lowering from `Stmt` to a physical ISA, allocator, or runtime.
  The [Compilation Contract](04-compilation.md) is an engineering argument, made per-instruction and kept inspectable; it is not a theorem.
- Only the Caliper `Stmt` under `Exec` is priced.
  Programs a higher-level language compiles to this machine typically also have other execution engines (a reference semantics, an interpreter).
  The cost theorems price the compiled Caliper artifact only, and the ratio between engines is not a constant: a step count certified here says nothing numerical about any other engine beyond whatever output-equality the compiler's own simulation theorem provides.
- Oracle calls are priced at one unit, not by their work.
  Oracles are computationally magic: a call costs exactly one time unit whatever the port, the arguments or the implementation, and what an implementation computes or stores is not accounted.
  A bound proved against an oracle is therefore a bound in calls plus Caliper steps; a concrete oracle is charged for real only by linking Caliper code in for it ([Oracles](07-oracles.md#linking-caliper-code-for-an-oracle)), or by an implementation argument about its routine ([Compilation](04-compilation.md#oracle-calls)).
- Oracle state is outside the memory metric.
  The bounds `D` and `M` cover the program's buffers, and `regPeak` its registers; words a program parks in an oracle's hidden state (a random-oracle table, a log kept by an implementation) are free.
- Ideal oracles have no realization.
  A specification against the uniform tape `uniformImpl` or the lazy random oracle `lazyRO` is about the ideal world.
  That an entropy source, a pseudorandom generator or a real hash behaves like the ideal oracle is a separate claim, not stated here; there is no relational or game-hop logic for such steps.
- `CostModel` is a parameter, not a fact about hardware.
  Every theorem is generic in `C`.
  The shipped `.unit` and `.cycles` tables are calibration choices, and the `cycles` entries are estimates (`memLoad := 4` assumes an L1 hit, `allocPerWord := 1` a cache-line-amortised first touch); no theorem relates them to any real chip.
- Abstract states are mathematical functions.
  `State` maps registers and buffer names through functions.
  That a backend realizes these as stack slots, machine registers and per-buffer vectors is part of the same informal contract, made credible by the finitely many statically-known names, not proved.
  Each buffer name also carries O(1) descriptor state (pointer, length, and any allocator-side capacity) outside the word-count metric.
- Total semantics at the edges.
  `udiv`/`umod` by zero follow the total `BitVec` semantics: division by zero yields 0.
  A native backend must insert the corresponding checks or establish the corresponding preconditions, which is bounded O(1) work per site, but that obligation lives in the contract, not in the proofs.
- Allocator realities are outside the metric.
  Allocator metadata, alignment, fragmentation, and code size are not measured.
  The peak `p` counts buffer words, made absolute by the `liveMem` theorems, but words-to-bytes, headers and padding are the allocator's business.
  The certified peak counts live buffer words, not the words an allocator has handed out.
  How far apart the two are depends on the allocator, not on a fixed factor: under a non-reclaiming bump arena every region a resize leaves behind is lost, so repeating `memResizeI b 1 ;; memResizeI b 0` `n` times has peak 1 but consumes `n` words, and growing a buffer one word at a time to `n` consumes `n(n+1)/2`.
  The bound that holds there is cumulative: the words allocated during a run are at most the running time when `1 ≤ allocPerWord`, since each resize to `n` is charged `n · allocPerWord`.
  Fixed per-buffer regions, as in the RV64 test lowering, need the sum of the buffers' capacities, and `Vec::resize` keeps its capacity when it shrinks.
  Only geometric growth with no frees keeps a copying bump arena within about twice the peak.
  A resize's peak is its whole new length, which covers a copying realloc holding the old and the new region at once; an in-place backend is over-approximated by up to the old length for that instant.
- Generation-time staging is unpriced.
  Builder programs, and compilers targeting this machine, unroll at *generation* time, so generated code size is proportional to their static parameters.
  The cost theorems price the runtime of the generated code; the size itself is visible as the instruction count under the unit model, but the generation work is Lean evaluation and carries no bound.
- Time data-independence is not a side-channel proof.
  `straight_time_eq` proves that the abstract time counter is the same on every input and every sequence of oracle answers.
  It does not cover memory-access addresses (`memLoad b i` costs one unit whatever the data-dependent index `i` is), memory profiles, or faults.
  Resize sizes do show up in the counter, since resizing is charged per word: the dynamic `memResize` is data-dependent and hence excluded from the straight-line fragment, while `memResizeI`'s size is syntactic.

## Trusted Base

Checking the theorems requires trusting the Lean kernel plus the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
Everything in this repository is proved without `native_decide` and without `sorry`; the pinned example numbers are `rfl`/`decide`/`#guard_msgs` evaluations.
The axiom audit [CaliperTest/Axioms.lean](../CaliperTest/Axioms.lean), built by `lake build CaliperTest`, checks every theorem in the `Caliper` and `CaliperExamples` libraries and fails the build if any depends on another axiom.
Downstream projects may additionally rely on `Lean.ofReduceBool` for their own concrete numerals.
`#print axioms <theorem>` is the audit tool.

We can inspect the axioms of a concrete theorem directly.
For example, this runnable query checks the theorem relating peak buffer growth to running time:

```lean
import Caliper.Core

#print axioms Caliper.Exec.peak_le_time
```

## Caveats / Next Steps

- Natural next steps: a performant runner beyond the reference interpreter, and refining the cost model toward a concrete backend.
- No backend consumes oracle calls: the RV64 test lowering rejects every `query`, tape draws included, so randomized and oracle-calling programs are not covered by the differential tests.
- The probabilistic layer has its own open items (a bridge from fixed-tape triples for every tape to the uniform world, an eager random oracle, a general forking lemma); they are listed in [Oracles](07-oracles.md#limitations-and-open-questions).
- A `Proc` record bundling `code`/`Pre`/`Post`/`time`/`space`/`spec` would package subroutines more tightly; the examples inline this pattern with plain `have`s for now.
- Registers in the examples use fixed conventions (callee-clobbered scratch); a register-window or parameterized-register discipline is mechanical to add (distinctness side conditions close by `decide`).
