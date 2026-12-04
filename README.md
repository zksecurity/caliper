<p align="center">
  <img src="assets/logo.svg" alt="Caliper" width="300">
</p>

Caliper is a Lean4 DSL for reasoning about running time and memory complexity of algorithms.

It arose from zkSecurity's need to model *concrete* complexities of algorithms,
for instance, the concrete cost of witness generation, extractors, cryptographic attacks and more.
By concrete, we mean that, we can reason about e.g. attacks taking $2^{50}$ steps,
in the presence of a concrete group of size $2^{250}$. It is intended to:

- Capture the meaning of "one computation step" on a modern, real-world CPU.
- Be easy to prove statements above in Lean.
- Easily extend to also prove *asymptotic* complexity bounds.

To do this, it is a very simple imperative language modelled after the RISC-V instruction set.
Each Caliper instruction corresponds (roughly) to a single RISC-V instruction.
The only datatype in Caliper is words of a fixed size, usually 64 bits.

We hope for Caliper to become the "yardstick" by which we can compare "real world" complexity in Lean.

## Randomized Computation

Caliper programs can call oracles: a `query` instruction sends argument registers to a port of an oracle interface and writes the answer words to destination registers, at a cost of exactly one time unit.
Oracles are computationally magic: whatever an implementation computes or stores is free beyond the unit call.
Implementations are stateful randomized Lean functions: a uniform sampler, a fixed tape, a lazily sampled random oracle, a real hash.
Randomness is one oracle, the tape port: a draw `Stmt.rand d` is one call to it, and under the uniform implementation it returns a uniformly random word.
Using randomized computation means that the running time is now modelled as a probability mass function (PMF),
mapping each running time (a natural number, or ∞ for the mass that faults, diverges or aborts) to its probability.
A program that calls no oracle runs the same against every implementation, and its runtime PMF is a point distribution.
Adversaries are Caliper code too: an extractor is a Caliper program that answers an adversary's calls with its own code (linking) and rewinds it by running it again.

## Specifications and Concrete Runtime Claims

A verifier states what a program must do and cost as a `Spec` (`Caliper/Spec.lean`): an oracle implementation, a cost model, inputs, a pre- and postcondition, and a selected expected-time bound, memory bound, or both, proved separately and recombined into one `ProbTriple`.
`Spec` needs nothing beyond Caliper.
The opt-in `CaliperConcrete` library (`lake build CaliperConcrete`) adds `ConcreteRuntime Sp D`: a program meeting `Sp` has a Concrete tree with digest `D`; a claim accepted by `#check_claim` shows it was written out in the build, and reads it back. See [docs/concrete-programs.md](docs/concrete-programs.md).


## Correspondence to RISC-V

A Caliper program can easily be translated into RISC-V assembly.
The only requirements are:

- Register allocation and liveness analysis: Caliper has an infinite number of registers (each of which "cost" 1 memory), while the real CPU has a finite number of registers.
- Supplying oracle answers: a call costs one unit whatever the oracle computes. A concrete oracle needs its own routine, or is linked in as Caliper code and then costs what that code costs; an ideal oracle (the uniform tape, a random oracle) has no lowering. The current RV64 test backend rejects every `query`, tape draws included.
- Implementing a heap: Caliper can resize (a zero-filling realloc: allocate, grow, shrink, free) arrays of words of variable size, hence a heap must be implemented.

Overall the goal of Caliper is that if a Caliper program can be proven to have computational cost $n$, 
then a real RISC-V program can be written which executes in $c \cdot n$ instructions on any reasonable RISC-V CPU
where $c$ is a small constant; roughly speaking we target $c < 10$ and have some tests with unicorn engine to sanity check this.
Similarly, if a Caliper program can be proven to have memory cost $m$, 
then a real RISC-V program can be written which uses $c \cdot m$ words of memory for a constant $c$; roughly speaking we target $c \ll 2$.

## Why Not RISC-V?

A natural question is why not just use RISC-V to reason about concrete running time directly?
The answer is that reasoning about RAM machines is complicated,
in particular, requiring reasoning about memory, including aliasing of memory locations.
Caliper sidesteps this by modelling memory as arrays of words which can only be atomically resized (allocated/grown/shrunk/freed) 
and cannot be aliased (there are no pointer types in Caliper, only indexes).
It also allows us to sidestep a bunch of complexity related to e.g. register spilling:
a real RISC-V CPU has only a finite number of registers, if you need additional variables in your program,
it requires the implementer loading/storing these variables from/to memory.

## Asymptotic Bounds

To enable asymptotic statements, the *register size* of Caliper is configurable,
for instance, it may be set to match the security parameter $\lambda$ of a scheme.
Enabling random access to a random memory of size $2^\lambda$.

## Outside The Scope

Caliper does not model all parts of a modern CPU,
and hence, Caliper performance is not 1-to-1 with runtime performance:
for instance, Caliper does not model caches, branch prediction, out-of-order execution, pipeline stalls or intrinsics available on some CPUs.
We think that modelling these, for theoretic purposes, would needlessly complicate the model and make comparison harder.

## Documentation

See the [documentation](docs/00-overview.md) for the machine definitions, resource bounds, and worked Lean examples.

## Building

```
lake exe cache get
lake build
```
