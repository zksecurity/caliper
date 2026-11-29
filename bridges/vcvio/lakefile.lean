import Lake
open Lake DSL

/-!
# CaliperVCVio: the bridge between Caliper's oracle machine and VCVio

A separate Lake package, following VCVio's own `Interop/` packaging: Caliper's core never
depends on VCVio, and Caliper users who do not need VCVio never resolve it.

* Caliper is required by path (`../..`), VCVio by commit.
* The pins equal Caliper's (Lean v4.36.0, Mathlib v4.36.0 = `fc4f59e`), so the bridge shares
  Caliper's dependency directory (`packagesDir`) and reuses its Mathlib build.
* Mathlib is required last, by release tag, so it stays authoritative over the inherited pins.
-/

package caliperVCVio where
  packagesDir := "../../.lake/packages"
  -- Mathlib and VCVio are module-system libraries; the bridge, like Caliper, is not.
  allowNonModules := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩]

require caliper from "../.."

require VCVio from git
  "https://github.com/dtumad/VCV-io" @ "779c38122cf85b638983eb1c5b6770a5d42c512a"

-- Declared last so this Mathlib pin stays authoritative (Lake resolves in reverse order).
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib CaliperVCVio where

/-- Worked examples: Caliper programs against VCVio oracles. -/
@[default_target]
lean_lib CaliperVCVioExamples where

/-- The axiom audit of the bridge (`CaliperVCVioTest/Axioms.lean`). -/
@[default_target]
lean_lib CaliperVCVioTest where
