import Caliper.Triple
import Concrete.Check

/-!
# Caliper programs as Concrete trees

`Stmt.tree` writes a program as a Concrete `Tree`: a node per statement, whose first child is a
leaf holding the constructor's tag and whose other children are its operands, in order. Numbers
(registers, buffers, immediates, word values, operator indices) are leaves holding their
shortest little-endian bytes (`Tree.ofNat`). The word width is not in the tree; the claim's
type fixes it.

`Stmt.ofTree?` reads a tree back, and `Stmt.ofTree?_tree` says it is a left inverse of
`Stmt.tree`, so the encoding is injective (`Stmt.tree_injective`). It is not a validator: it
also accepts trees that are not encodings (a zero written with a byte, an immediate of `w` bits
or more), so a tree from elsewhere should be checked by re-encoding. `Stmt.ofDag?` decodes the
DAG `#check_claim` returns, once per distinct node, keeping the sharing.

A claim is `ClaimSpec S D`: some program meeting the verifier's specification `S` has a tree
with digest `D`. `S` fixes one cost model, tape, input type, precondition and postcondition, and
selects a time bound, a memory bound, or both, so the selected bounds are about the same program
and the same executions (`Spec.Holds.triple`). The claim is a Concrete `ClaimTree`, so
`#check_claim` checks it and reads the tree back. That readback rests on Concrete's reader, as
stated in `Concrete/Check.lean`; this file proves the step from the tree to the program
(`ClaimProgram.extract`).
-/

namespace Caliper

open Concrete

variable {w : ℕ}

def UnOp.index : UnOp → ℕ
  | .not => 0 | .neg => 1 | .isZero => 2 | .isNonZero => 3

def UnOp.ofIndex? : ℕ → Option UnOp
  | 0 => some .not | 1 => some .neg | 2 => some .isZero | 3 => some .isNonZero | _ => none

def BinOp.index : BinOp → ℕ
  | .add => 0 | .sub => 1 | .mul => 2 | .mulhi => 3 | .udiv => 4 | .umod => 5 | .and => 6
  | .or => 7 | .xor => 8 | .shl => 9 | .shr => 10 | .eq => 11 | .ne => 12 | .ult => 13
  | .ule => 14

def BinOp.ofIndex? : ℕ → Option BinOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .mulhi | 4 => some .udiv
  | 5 => some .umod | 6 => some .and | 7 => some .or | 8 => some .xor | 9 => some .shl
  | 10 => some .shr | 11 => some .eq | 12 => some .ne | 13 => some .ult | 14 => some .ule
  | _ => none

theorem UnOp.ofIndex?_index (op : UnOp) : UnOp.ofIndex? op.index = some op := by
  cases op <;> rfl

theorem BinOp.ofIndex?_index (op : BinOp) : BinOp.ofIndex? op.index = some op := by
  cases op <;> rfl

/-- A number as a leaf. -/
abbrev num (n : ℕ) : Tree := Tree.ofNat n

/-- The number a leaf holds. Every leaf holds one; `num_val` inverts `num`. -/
def val? : Tree → Option ℕ
  | .leaf bs => some (leValue bs)
  | .node _ => none

theorem num_val (n : ℕ) : val? (num n) = some n := by
  simp [val?, leValue_natBytes]

/-- A program as a tree: `node (tag :: operands)`, sub-statements in place. -/
def Stmt.tree : Stmt w → Tree
  | .skip => .node [num 0]
  | .seq a b => .node [num 1, a.tree, b.tree]
  | .imm d v => .node [num 2, num d, num v.toNat]
  | .rand d => .node [num 3, num d]
  | .mov d a => .node [num 4, num d, num a]
  | .un op d a => .node [num 5, num op.index, num d, num a]
  | .bin op d a b => .node [num 6, num op.index, num d, num a, num b]
  | .memResize b n => .node [num 7, num b, num n]
  | .memResizeI b n => .node [num 8, num b, num n.toNat]
  | .memLen d b => .node [num 9, num d, num b]
  | .memLoad d b i => .node [num 10, num d, num b, num i]
  | .memStore b i s => .node [num 11, num b, num i, num s]
  | .ifNZ c t e => .node [num 12, num c, t.tree, e.tree]
  | .whileNZ g c b => .node [num 13, g.tree, num c, b.tree]

/-- Decode one node from its children, each given as the number it holds (if a leaf) and the
statement it decodes to (if any). Shared by the tree and the DAG decoders. -/
def decodeNode (w : ℕ) : List (Option ℕ × Option (Stmt w)) → Option (Stmt w)
  | [(some 0, _)] => some .skip
  | [(some 3, _), (x, _)] => do pure (.rand (← x))
  | [(some t, _), (x, a), (y, b)] => do
    match t with
    | 1 => pure (.seq (← a) (← b))
    | 2 => pure (.imm (← x) (BitVec.ofNat w (← y)))
    | 4 => pure (.mov (← x) (← y))
    | 7 => pure (.memResize (← x) (← y))
    | 8 => pure (.memResizeI (← x) (BitVec.ofNat w (← y)))
    | 9 => pure (.memLen (← x) (← y))
    | _ => none
  | [(some t, _), (x, a), (y, b), (z, c)] => do
    match t with
    | 5 => pure (.un (← UnOp.ofIndex? (← x)) (← y) (← z))
    | 10 => pure (.memLoad (← x) (← y) (← z))
    | 11 => pure (.memStore (← x) (← y) (← z))
    | 12 => pure (.ifNZ (← x) (← b) (← c))
    | 13 => pure (.whileNZ (← a) (← y) (← c))
    | _ => none
  | [(some 6, _), (o, _), (x, _), (y, _), (z, _)] => do
    pure (.bin (← BinOp.ofIndex? (← o)) (← x) (← y) (← z))
  | _ => none

/-- Read a tree back as a program at word width `w`. -/
def Stmt.ofTree? (w : ℕ) : Tree → Option (Stmt w)
  | .leaf _ => none
  | .node cs => decodeNode w (cs.map fun x => (val? x, Stmt.ofTree? w x))

theorem Stmt.ofTree?_tree (c : Stmt w) : Stmt.ofTree? w c.tree = some c := by
  induction c with
  | seq a b iha ihb => simp [Stmt.tree, Stmt.ofTree?, decodeNode, val?, leValue_natBytes, iha, ihb]
  | ifNZ c t e iht ihe => simp [Stmt.tree, Stmt.ofTree?, decodeNode, val?, leValue_natBytes, iht, ihe]
  | whileNZ g c b ihg ihb => simp [Stmt.tree, Stmt.ofTree?, decodeNode, val?, leValue_natBytes, ihg, ihb]
  | un op d a => simp [Stmt.tree, Stmt.ofTree?, decodeNode, val?, leValue_natBytes, UnOp.ofIndex?_index]
  | bin op d a b => simp [Stmt.tree, Stmt.ofTree?, decodeNode, val?, leValue_natBytes, BinOp.ofIndex?_index]
  | _ => simp [Stmt.tree, Stmt.ofTree?, decodeNode, val?, leValue_natBytes]

theorem Stmt.tree_injective : Function.Injective (Stmt.tree (w := w)) := by
  intro a b h
  have := Stmt.ofTree?_tree a
  rw [h, Stmt.ofTree?_tree] at this
  exact (Option.some.inj this).symm

/-- Decode the DAG `#check_claim` returns, bottom-up, once per distinct node. Equal sub-trees
decode to one shared statement, so the cost is linear in the DAG, not in the expanded tree. -/
def Stmt.ofDag? (w : ℕ) (g : Witness.Dag) : Option (Stmt w) := Id.run do
  let mut vals : Array (Option ℕ) := #[]
  let mut stmts : Array (Option (Stmt w)) := #[]
  for n in g.nodes do
    match n with
    | .leaf bs =>
      vals := vals.push (some (leValue bs))
      stmts := stmts.push none
    | .node cs =>
      let kids := cs.toList.map fun i => (vals[i]?.join, stmts[i]?.join)
      vals := vals.push none
      stmts := stmts.push (decodeNode w kids)
  return stmts.back?.join

/-- Some program with property `R` has a tree with digest `D`. -/
def ClaimProgram (R : Stmt w → Prop) (D : ℕ) : Prop :=
  ClaimTree (fun t => ∃ c : Stmt w, c.tree = t ∧ R c) D

/-- The tree read back from a proof of `ClaimProgram R D` decodes to a program with property
`R`: the tree is some program's, and decoding inverts the encoding. -/
theorem ClaimProgram.extract {R : Stmt w → Prop} {t : Tree}
    (h : ∃ c : Stmt w, c.tree = t ∧ R c) : ∃ c, Stmt.ofTree? w t = some c ∧ R c := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨c, Stmt.ofTree?_tree c, hc⟩

/-! ## Specifications

A verifier states what it wants of a program as a `Spec`: one cost model, tape, input type,
precondition and postcondition, and a selection of bounds. All selected bounds then concern the
same program and, by determinism, the same execution from each admissible state. -/

/-- What a program must do and what it may cost. The memory bound is on buffer growth relative
to the initial state (net, then peak), as in `SpaceTriple`; it does not count registers or
forbid freeing and reallocating. -/
structure Spec (w : ℕ) where
  C : CostModel
  tape : RandomTape w
  Input : Type
  Pre : Input → State w → Prop
  Post : Input → State w → Prop
  /-- The time bound for each input, if claimed. -/
  time : Option (Input → ℕ) := none
  /-- The net and peak buffer-growth bounds for each input, if claimed. -/
  space : Option (Input → ℤ × ℤ) := none

/-- `c` meets every bound `S` selects. -/
def Spec.Holds (S : Spec w) (c : Stmt w) : Prop :=
  ∀ i, (∀ T ∈ S.time, TimeTriple S.C S.tape (S.Pre i) c (S.Post i) (T i)) ∧
    (∀ B ∈ S.space, SpaceTriple S.C S.tape (S.Pre i) c (S.Post i) (B i).1 (B i).2)

/-- With both bounds selected, they hold of one execution. -/
theorem Spec.Holds.triple {S : Spec w} {c : Stmt w} {T : S.Input → ℕ} {B : S.Input → ℤ × ℤ}
    (h : S.Holds c) (hT : S.time = some T) (hB : S.space = some B) (i : S.Input) :
    Triple S.C S.tape (S.Pre i) c (fun s => S.Post i s ∧ S.Post i s) (T i) (B i).1 (B i).2 :=
  ((h i).1 T (by simp [hT])).and_space ((h i).2 B (by simp [hB]))

/-- Some program meeting `S` has a tree with digest `D`. -/
def ClaimSpec (S : Spec w) (D : ℕ) : Prop := ClaimProgram S.Holds D

/-- Close `a = b` with `Eq.refl a`, leaving the check to the kernel. The elaborator's `rfl`
gives up on programs of about a thousand instructions; the kernel does not. -/
elab "tree_rfl" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← g.getType).eq? | throwError "tree_rfl: the goal is not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)
  Lean.Elab.Tactic.replaceMainGoal []

end Caliper
