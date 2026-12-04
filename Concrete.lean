import Concrete.Bytes
import Concrete.Sha3
import Concrete.Tree
import Concrete.Basic
import Concrete.Witness
import Concrete.Check

/-!
# Concrete (vendored core)

Concrete's core at zksecurity/concrete@2873af7, vendored without its specification module, with
named witnesses added (`Concrete/Witness.lean`), and cut down to what Caliper uses: claims about
trees (`ClaimTree`) only. It is used only by the opt-in `CaliperConcrete` library; nothing in
`Caliper`, `CaliperExamples` or `CaliperTest` imports it.
-/
