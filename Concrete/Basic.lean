import Concrete.Tree

/-!
# Concrete trees

* `ConcreteTree t D`: the tree `t` has digest `D`.
* `ClaimTree P D`: some tree with property `P` has digest `D`.

In a claim, a theorem whose type is `claim D` with `D` written as a numeral and the witness
written in the proof (checked by `Concrete.Check`), `D` names the witness: two witnesses with the
same digest would be a SHA3-256 collision (`ConcreteTree.binding`).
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

/-! ## Claims

A claim fixed by a verifier has this form. Its proof must write the witness out
(`Concrete.Witness`). -/

/-- Some tree with property `P` has digest `D`. -/
def ClaimTree (P : Tree → Prop) (D : Nat) : Prop := ∃ t, P t ∧ ConcreteTree t D

end Concrete
