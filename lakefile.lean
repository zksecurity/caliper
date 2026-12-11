import Lake
open Lake DSL

package caliper where
  -- Mathlib is a module-system library; Caliper's files are not, which is deliberate.
  allowNonModules := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib Caliper where

/-- Executable examples and their proofs; built in CI. -/
@[default_target]
lean_lib CaliperExamples where

/-- Test-only: RV64 lowering, differential-vector exporter and the axiom audit. Not
imported by `Caliper`; users running `lake build Caliper` never build it. -/
lean_lib CaliperTest where

-- Concrete is pinned to the same Lean and Mathlib; declared before Mathlib so that Mathlib's pin
-- stays authoritative (Lake resolves in reverse order).
require concrete from git "https://github.com/zksecurity/concrete" @ "74c719236af5d4818e41299b13e918f7d0ec2f02"

require mathlib from git "https://github.com/leanprover-community/mathlib4"@"fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

/-- Opt-in: Caliper programs as Concrete trees, and `ConcreteRuntime`: a program meeting a
`Caliper.Spec` has a tree with a given digest; accepted by `#check_claim`, the program was
written out in the build. Depends on `Caliper` and `Concrete`; not a
default target and not imported by `Caliper`, `CaliperExamples` or `CaliperTest`, so
`lake build Caliper` builds no Concrete module. Built in CI. -/
lean_lib CaliperConcrete where
