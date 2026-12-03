import CaliperTest.RV64
import CaliperTest.Export
import CaliperTest.Axioms

/-!
# CaliperTest: differential-testing harness support (test-only, UNVERIFIED)

A separate library target the `Caliper` library does not import: `lake build
Caliper` never builds it, and nothing in it is proved (the audit checks the proofs of
the other libraries).

* `CaliperTest/RV64.lean`: RV64IM encoder and a Caliper → RV64 lowering.
* `CaliperTest/Export.lean`: emits JSON differential test vectors for the corpus,
  with expected values computed by the reference interpreter. Run it with
  `lake env lean --run CaliperTest/Export.lean`.
* `CaliperTest/Axioms.lean`: the axiom audit. It prints the axioms of the headline
  theorems and fails the build if any theorem or definition of the `Caliper` or
  `CaliperExamples` libraries depends on an axiom beyond `propext`, `Classical.choice` and
  `Quot.sound`, or if those libraries declare an `axiom`.

The vectors are executed by `tests/run_unicorn.py` on the Unicorn emulator, which
checks results and reports the per-program lowering constant `c` = RV64 instructions
/ Caliper steps.
-/
