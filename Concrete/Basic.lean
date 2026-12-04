import Concrete.Tree

/-!
# Concrete trees and numbers

* `ConcreteTree t D`: the tree `t` has digest `D`.
* `ConcreteNat n D`: the number `n`, as a leaf holding its bytes, has digest `D`.
* `Concrete t`: a class carrying a digest of `t` with its proof. Instances compose: a node is
  concrete when its children are, and its digest is computed from theirs, so a part with a
  proved digest is not hashed again.

In a claim, a theorem whose type is `claim D` with `D` written as a numeral and, for an
existential claim, the witness written in the proof (checked by `Concrete.Check`), `D` names the
witness: two witnesses with the same digest would be a SHA3-256 collision
(`ConcreteTree.binding`).
-/

namespace Concrete

/-- The tree `t` is concrete, with digest `D`. -/
def ConcreteTree (t : Tree) (D : Nat) : Prop := t.digest = D

instance (t : Tree) (D : Nat) : Decidable (ConcreteTree t D) :=
  inferInstanceAs (Decidable (_ = _))

/-- Two trees with the same digest are equal, or SHA3-256 has a collision between two inputs
hashed while computing the two digests. -/
theorem ConcreteTree.binding {t t' : Tree} {D : Nat} (h : ConcreteTree t D)
    (h' : ConcreteTree t' D) : t = t' ∨ CollidesIn t.inputs t'.inputs :=
  Tree.digest_located t t' (h.trans h'.symm)

/-- Each tree has the digest at the same position. -/
inductive AllConcrete : List Tree → List Nat → Prop
  | nil : AllConcrete [] []
  | cons {t : Tree} {ts : List Tree} {d : Nat} {ds : List Nat} :
      ConcreteTree t d → AllConcrete ts ds → AllConcrete (t :: ts) (d :: ds)

theorem AllConcrete.map_digest {cs : List Tree} {ds : List Nat} (h : AllConcrete cs ds) :
    cs.map Tree.digest = ds := by
  induction h with
  | nil => rfl
  | cons ht _ ih => rw [List.map_cons, ht, ih]

/-- A node is concrete with the digest computed from its children's digests. For example
`ConcreteTree.node (.cons ha (.cons hb .nil)) (by decide +kernel)`. -/
theorem ConcreteTree.node {cs : List Tree} {ds : List Nat} {D : Nat}
    (h : AllConcrete cs ds) (hd : nodeDigest ds = D) : ConcreteTree (.node cs) D := by
  rw [ConcreteTree, Tree.digest_node, h.map_digest, hd]

/-! ## Numbers -/

/-- A number as a tree: a leaf holding its bytes, lowest first, without trailing zeros. -/
abbrev Tree.ofNat (n : Nat) : Tree := .leaf (natBytes n)

theorem Tree.ofNat_injective : Function.Injective Tree.ofNat :=
  fun _ _ h => natBytes_injective (Tree.leaf.inj h)

/-- The number `n` is concrete, with digest `D`. -/
def ConcreteNat (n D : Nat) : Prop := ConcreteTree (Tree.ofNat n) D

instance (n D : Nat) : Decidable (ConcreteNat n D) :=
  inferInstanceAs (Decidable (ConcreteTree _ _))

/-- Two numbers with the same digest are equal, or SHA3-256 has a collision between the two
inputs hashed. -/
theorem ConcreteNat.binding {n n' D : Nat} (h : ConcreteNat n D) (h' : ConcreteNat n' D) :
    n = n' ∨ CollidesIn (Tree.ofNat n).inputs (Tree.ofNat n').inputs :=
  (ConcreteTree.binding h h').imp (fun e => Tree.ofNat_injective e) id

/-! ## Claims

A claim fixed by a verifier usually has one of these forms. Its proof must write the witness
(`Concrete.Witness`): `⟨1000003, hp, hd⟩`, or `⟨witness% t, hp, by concrete_tree⟩` for a tree. -/

/-- Some number with property `P` has digest `D`. -/
def ClaimNat (P : Nat → Prop) (D : Nat) : Prop := ∃ n, P n ∧ ConcreteNat n D

/-- Some tree with property `P` has digest `D`. -/
def ClaimTree (P : Tree → Prop) (D : Nat) : Prop := ∃ t, P t ∧ ConcreteTree t D

end Concrete

/-! ## Composing concrete parts -/

/-- A digest of `t`, with its proof. Declare an instance for each part whose digest is
proved; a tree built from such parts then gets an instance whose digest is computed from
theirs. -/
class Concrete (t : Concrete.Tree) where
  digest : Nat
  concrete : Concrete.ConcreteTree t digest

/-- Digests of a list of trees, with their proof. -/
class Concrete.All (cs : List Concrete.Tree) where
  digests : List Nat
  concrete : cs.map Concrete.Tree.digest = digests

namespace Concrete

instance : All [] := ⟨[], rfl⟩

instance {c : Tree} {cs : List Tree} [hc : Concrete c] [hcs : All cs] : All (c :: cs) :=
  ⟨hc.digest :: hcs.digests, by rw [List.map_cons, hc.concrete, hcs.concrete]⟩

/-- A node is concrete when its children are. Low priority, so that a declared instance for a
particular node is used instead of recomputing its digest. -/
instance (priority := low) {cs : List Tree} [h : All cs] : Concrete (.node cs) :=
  ⟨nodeDigest h.digests, by rw [ConcreteTree, Tree.digest_node, h.concrete]⟩

/-- A leaf is concrete; its digest is computed. Low priority, like the node instance. -/
instance (priority := low) {bs : List Byte} : Concrete (.leaf bs) := ⟨(Tree.leaf bs).digest, rfl⟩

/-- `t` has digest `D` when the digest of its instance evaluates to `D`. -/
theorem ConcreteTree.of_instance (t : Tree) [h : Concrete t] {D : Nat} (hd : h.digest = D) :
    ConcreteTree t D :=
  hd ▸ h.concrete

end Concrete
