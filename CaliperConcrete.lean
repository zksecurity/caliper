import CaliperConcrete.Program
import CaliperConcrete.Named
import CaliperConcrete.Examples
import CaliperConcrete.Oracle
import CaliperConcrete.Axioms

/-!
# CaliperConcrete: concrete runtime claims (opt-in)

Caliper programs as Concrete trees, and claims that a program meets a verifier-owned
`Caliper.Spec` and has a tree with a given digest, which shows it was computed in the build
(`#check_runtime`, `docs/concrete-programs.md`). A separate library:
it depends on `Caliper` and on Concrete (a Lake dependency), and nothing in `Caliper`,
`CaliperExamples` or `CaliperTest` imports it, so `lake build Caliper` builds no Concrete
module. It is not a default target; build it with `lake build CaliperConcrete`.

* `CaliperConcrete/Program.lean`: the tree encoding of `Stmt ι w` (ports through `Encodable`),
  its decoders, `ConcreteProgram`, `ConcreteProgram.extract`, `ConcreteRuntime` and
  `#check_runtime`.
* `CaliperConcrete/Named.lean`: `concrete_program` and `defineProgram`, named programs and
  imports.
* `CaliperConcrete/Examples.lean`: the buffer sum with separate time and memory theorems under
  one `Spec`, and the tests of naming, sharing and generation, with the refusals.
* `CaliperConcrete/Oracle.lean`: the random-oracle game claimed concretely against
  `uniformImpl.sum (lazyRO 1)`, and named oracle programs.
* `CaliperConcrete/Axioms.lean`: the axiom audit of this library.
-/
