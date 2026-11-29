import Caliper.Core
import Concrete.Check

/-!
# Caliper programs as Concrete trees

`Stmt.tree` writes a program as a Concrete `Tree`: a node per statement, whose first child is a
leaf holding the constructor's tag and whose other children are its operands, in order. Numbers
(registers, buffers, immediates, word values, operator indices) are leaves holding their
shortest little-endian bytes (`Tree.ofNat`).

`Stmt.ofTree?` reads a tree back, and `Stmt.ofTree?_tree` says it inverts `Stmt.tree`, so the
encoding is injective (`Stmt.tree_injective`).

`ClaimProgram R D` says some program with property `R` has a tree with digest `D`. It is a
`ClaimTree`, so Concrete's `#check_claim` checks it and reads the tree back from the proof.
`R` is any statement about the program, typically a conjunction of its runtime and memory
bounds. Because the bounds and the committed tree sit under one binder, they are about the same
program, and `ClaimProgram.extract` recovers it from the tree `#check_claim` returns.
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

/-- Read a tree back as a program at word width `w`. -/
def Stmt.ofTree? (w : ℕ) : Tree → Option (Stmt w)
  | .node [t] => do
    let 0 ← val? t | none
    pure .skip
  | .node [t, x, y] => do
    match ← val? t with
    | 1 => pure (.seq (← Stmt.ofTree? w x) (← Stmt.ofTree? w y))
    | 2 => pure (.imm (← val? x) (BitVec.ofNat w (← val? y)))
    | 4 => pure (.mov (← val? x) (← val? y))
    | 7 => pure (.memResize (← val? x) (← val? y))
    | 8 => pure (.memResizeI (← val? x) (BitVec.ofNat w (← val? y)))
    | 9 => pure (.memLen (← val? x) (← val? y))
    | _ => none
  | .node [t, x] => do
    let 3 ← val? t | none
    pure (.rand (← val? x))
  | .node [t, x, y, z] => do
    match ← val? t with
    | 5 => pure (.un (← UnOp.ofIndex? (← val? x)) (← val? y) (← val? z))
    | 10 => pure (.memLoad (← val? x) (← val? y) (← val? z))
    | 11 => pure (.memStore (← val? x) (← val? y) (← val? z))
    | 12 => pure (.ifNZ (← val? x) (← Stmt.ofTree? w y) (← Stmt.ofTree? w z))
    | 13 => pure (.whileNZ (← Stmt.ofTree? w x) (← val? y) (← Stmt.ofTree? w z))
    | _ => none
  | .node [t, o, x, y, z] => do
    let 6 ← val? t | none
    pure (.bin (← BinOp.ofIndex? (← val? o)) (← val? x) (← val? y) (← val? z))
  | _ => none

theorem Stmt.ofTree?_tree (c : Stmt w) : Stmt.ofTree? w c.tree = some c := by
  induction c with
  | seq a b iha ihb => simp [Stmt.tree, Stmt.ofTree?, num_val, iha, ihb]
  | ifNZ c t e iht ihe => simp [Stmt.tree, Stmt.ofTree?, num_val, iht, ihe]
  | whileNZ g c b ihg ihb => simp [Stmt.tree, Stmt.ofTree?, num_val, ihg, ihb]
  | un op d a => simp [Stmt.tree, Stmt.ofTree?, num_val, UnOp.ofIndex?_index]
  | bin op d a b => simp [Stmt.tree, Stmt.ofTree?, num_val, BinOp.ofIndex?_index]
  | _ => simp [Stmt.tree, Stmt.ofTree?, num_val]

theorem Stmt.tree_injective : Function.Injective (Stmt.tree (w := w)) := by
  intro a b h
  have := Stmt.ofTree?_tree a
  rw [h, Stmt.ofTree?_tree] at this
  exact (Option.some.inj this).symm

/-- Some program with property `R` has a tree with digest `D`. -/
def ClaimProgram (R : Stmt w → Prop) (D : ℕ) : Prop :=
  ClaimTree (fun t => ∃ c : Stmt w, c.tree = t ∧ R c) D

/-- The tree `#check_claim` reads from a proof of `ClaimProgram R D` decodes to a program with
property `R`: the tree is some program's, and decoding inverts the encoding. -/
theorem ClaimProgram.extract {R : Stmt w → Prop} {t : Tree}
    (h : ∃ c : Stmt w, c.tree = t ∧ R c) : ∃ c, Stmt.ofTree? w t = some c ∧ R c := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨c, Stmt.ofTree?_tree c, hc⟩

end Caliper
