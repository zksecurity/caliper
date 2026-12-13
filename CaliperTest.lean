import CaliperTest.Axioms

/-!
# CaliperTest: the axiom audit

A separate library target the `Caliper` library does not import: `lake build Caliper`
never builds it.

* `CaliperTest/Axioms.lean`: prints the axioms of the headline theorems and fails the
  build if any theorem or definition of the `Caliper` or `CaliperExamples` libraries
  depends on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`, or if those
  libraries declare an `axiom`.
-/
