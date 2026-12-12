import Caliper.Spec
import Concrete.Check

/-!
# Caliper programs as Concrete trees, and `ConcreteRuntime`

`Stmt.tree` writes a program `c : Stmt ι w` as a Concrete `Tree`: a node per statement, whose
first child is a leaf holding the constructor's tag and whose other children are its operands,
in order. Numbers (registers, buffers, immediates, word values, operator indices) are leaves
holding their shortest big-endian bytes (`num`). Sub-statements are children.

**Ports.** A port `o : ι` is written as the number `Encodable.encode o`, so the encoding needs
`[Encodable ι]` (`Sum` and `Empty` have Mathlib's instances; `TapeOp` gets one below, an example
port type gets one next to it). A call `.query o dsts args` is the flat node
`[3, encode o, |dsts|, dsts…, args…]`; the length of `dsts` makes the split of the register
leaves unambiguous. A tape draw is a call to the tape port, so it has no tag of its own. Neither
the word width nor the port type is in the tree; the claim's type fixes both.

`Stmt.ofTree?` reads a tree back, and `Stmt.ofTree?_tree` says it is a left inverse of
`Stmt.tree` (ports through `Encodable.encodek`), so the encoding is injective
(`Stmt.tree_injective`). It is not a validator: it also accepts trees that are not encodings (a
zero written with a byte, a leading zero byte, an immediate of `w` bits or more, an announced split larger than the
number of register leaves), so a tree from elsewhere should be checked by re-encoding. `Stmt.ofDag?`
decodes the DAG `#check_claim` returns, once per distinct node, keeping the sharing, with the
same per-node decoder.

The claim is `ConcreteRuntime Sp c D`: the program `c` meets the verifier-owned `Caliper.Spec`
`Sp` (`Runtime Sp c`) and its tree has digest `D`. `#check_runtime` checks it. A claim that
names only the digest is `ConcreteProgram R D`: some program with property `R` has a concrete
tree with digest `D`. It has Concrete's claim shape, `∃ t, Q t ∧ ConcreteTree t D`, so
`#check_claim` checks it and reads the tree back. That readback rests on Concrete's reader, as
stated in Concrete's `Concrete/Check.lean`; this file proves the step from the tree to the
program (`ConcreteProgram.extract`).
-/

namespace Caliper

open Concrete

variable {ι : Type} {w : ℕ}

/-! ## Operator and port codes -/

/-- The index of a unary operator, its code in the tree. -/
def UnOp.index : UnOp → ℕ
  | .not => 0 | .neg => 1 | .isZero => 2 | .isNonZero => 3

/-- The unary operator with a given index. -/
def UnOp.ofIndex? : ℕ → Option UnOp
  | 0 => some .not | 1 => some .neg | 2 => some .isZero | 3 => some .isNonZero | _ => none

/-- The index of a binary operator, its code in the tree. -/
def BinOp.index : BinOp → ℕ
  | .add => 0 | .sub => 1 | .mul => 2 | .mulhi => 3 | .udiv => 4 | .umod => 5 | .and => 6
  | .or => 7 | .xor => 8 | .shl => 9 | .shr => 10 | .eq => 11 | .ne => 12 | .ult => 13
  | .ule => 14

/-- The binary operator with a given index. -/
def BinOp.ofIndex? : ℕ → Option BinOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .mulhi | 4 => some .udiv
  | 5 => some .umod | 6 => some .and | 7 => some .or | 8 => some .xor | 9 => some .shl
  | 10 => some .shr | 11 => some .eq | 12 => some .ne | 13 => some .ult | 14 => some .ule
  | _ => none

theorem UnOp.ofIndex?_index (op : UnOp) : UnOp.ofIndex? op.index = some op := by
  cases op <;> rfl

theorem BinOp.ofIndex?_index (op : BinOp) : BinOp.ofIndex? op.index = some op := by
  cases op <;> rfl

/-- The tape port is code `0`. -/
instance : Encodable TapeOp where
  encode _ := 0
  decode n := if n = 0 then some .rand else none
  encodek := fun | .rand => rfl

/-! ## The encoding -/

/-- The number of bytes of `n`, with `f` steps at most: none for zero. -/
def byteLenAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else byteLenAux f (n / 256) + 1

/-- The number of bytes of `n`: none for zero. -/
def byteLen (n : ℕ) : ℕ := byteLenAux n n

theorem lt_pow_byteLenAux {f n : ℕ} (h : n ≤ f) : n < 256 ^ byteLenAux f n := by
  induction f generalizing n with
  | zero => obtain rfl : n = 0 := by omega
            decide
  | succ f ih =>
    unfold byteLenAux
    split
    · subst n; decide
    · have := ih (n := n / 256) (by omega)
      rw [Nat.pow_succ]
      omega

theorem lt_pow_byteLen (n : ℕ) : n < 256 ^ byteLen n := lt_pow_byteLenAux (Nat.le_refl n)

/-- A number as a leaf: its bytes, big-endian, without leading zero bytes. -/
def num (n : ℕ) : Tree := .leaf (beBytes (byteLen n) n)

/-- The number a leaf holds. Every leaf holds one; `num_val` inverts `num`. -/
def val? : Tree → Option ℕ
  | .leaf bs => some (beValue bs)
  | .node _ => none

@[simp] theorem num_val (n : ℕ) : val? (num n) = some n := by
  simp [num, val?, beValue_beBytes (lt_pow_byteLen n)]

/-- A program as a tree: `node (tag :: operands)`, sub-statements in place, a port as its
`Encodable` code. -/
def Stmt.tree [Encodable ι] : Stmt ι w → Tree
  | .skip => .node [num 0]
  | .seq a b => .node [num 1, a.tree, b.tree]
  | .imm d v => .node [num 2, num d, num v.toNat]
  | .query o dsts args =>
    .node (num 3 :: num (Encodable.encode o) :: num dsts.length :: (dsts ++ args).map num)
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

/-- Decode one node from its tag and its other children, each given as the number it holds (if
a leaf) and the statement it decodes to (if any). Shared by the tree and the DAG decoders. -/
def decodeTag (ι : Type) [Encodable ι] (w : ℕ) :
    ℕ → List (Option ℕ × Option (Stmt ι w)) → Option (Stmt ι w)
  | 0, [] => some .skip
  | 1, [(_, a), (_, b)] => do pure (.seq (← a) (← b))
  | 2, [(x, _), (y, _)] => do pure (.imm (← x) (BitVec.ofNat w (← y)))
  | 3, (o, _) :: (k, _) :: rest => do
    let o ← Encodable.decode (← o)
    let k ← k
    let regs ← rest.mapM (·.1)
    pure (.query o (regs.take k) (regs.drop k))
  | 4, [(x, _), (y, _)] => do pure (.mov (← x) (← y))
  | 5, [(o, _), (x, _), (y, _)] => do pure (.un (← UnOp.ofIndex? (← o)) (← x) (← y))
  | 6, [(o, _), (x, _), (y, _), (z, _)] => do
    pure (.bin (← BinOp.ofIndex? (← o)) (← x) (← y) (← z))
  | 7, [(x, _), (y, _)] => do pure (.memResize (← x) (← y))
  | 8, [(x, _), (y, _)] => do pure (.memResizeI (← x) (BitVec.ofNat w (← y)))
  | 9, [(x, _), (y, _)] => do pure (.memLen (← x) (← y))
  | 10, [(x, _), (y, _), (z, _)] => do pure (.memLoad (← x) (← y) (← z))
  | 11, [(x, _), (y, _), (z, _)] => do pure (.memStore (← x) (← y) (← z))
  | 12, [(x, _), (_, b), (_, c)] => do pure (.ifNZ (← x) (← b) (← c))
  | 13, [(_, a), (y, _), (_, c)] => do pure (.whileNZ (← a) (← y) (← c))
  | _, _ => none

/-- Decode one node from its children: the first is the tag. -/
def decodeNode (ι : Type) [Encodable ι] (w : ℕ) :
    List (Option ℕ × Option (Stmt ι w)) → Option (Stmt ι w)
  | (some t, _) :: cs => decodeTag ι w t cs
  | _ => none

/-- Read a tree back as a program over the ports `ι` at word width `w`. -/
def Stmt.ofTree? (ι : Type) [Encodable ι] (w : ℕ) : Tree → Option (Stmt ι w)
  | .leaf _ => none
  | .node cs => decodeNode ι w (cs.map fun x => (val? x, Stmt.ofTree? ι w x))

private theorem mapM_some (xs : List ℕ) : xs.mapM (fun x => (some x : Option ℕ)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih]

theorem Stmt.ofTree?_tree [Encodable ι] (c : Stmt ι w) : Stmt.ofTree? ι w c.tree = some c := by
  induction c with
  | seq a b iha ihb => simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag, iha, ihb]
  | ifNZ c t e iht ihe => simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag, iht, ihe]
  | whileNZ g c b ihg ihb => simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag, ihg, ihb]
  | query o dsts args =>
    simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag, Function.comp_def, mapM_some,
      Encodable.encodek]
  | un op d a => simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag, UnOp.ofIndex?_index]
  | bin op d a b => simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag, BinOp.ofIndex?_index]
  | _ => simp [Stmt.tree, Stmt.ofTree?, decodeNode, decodeTag]

theorem Stmt.tree_injective [Encodable ι] : Function.Injective (Stmt.tree (ι := ι) (w := w)) := by
  intro a b h
  have := Stmt.ofTree?_tree a
  rw [h, Stmt.ofTree?_tree] at this
  exact (Option.some.inj this).symm

/-- What a node of a DAG decodes to: the number it holds (if a leaf) and the statement it
decodes to (if any). -/
abbrev DagEntry (ι : Type) (w : ℕ) := Option ℕ × Option (Stmt ι w)

/-- Decode a DAG bottom-up, once per distinct node, and return the root's statement. Equal
sub-trees decode to one shared statement, so the cost is linear in the DAG, not in the expanded
tree. It agrees with `Stmt.ofTree?` on the expanded tree, the proved decoder
(`Stmt.ofTree?_tree`), node by node through `decodeNode`; the traversal itself is not proved. -/
def Stmt.ofDag? (ι : Type) [Encodable ι] (w : ℕ) (g : Witness.Dag) : Option (Stmt ι w) := Id.run do
  let mut es : Array (DagEntry ι w) := #[]
  for n in g.nodes do
    es := es.push <| match n with
      | .leaf bs => (some (beValue bs), none)
      | .node cs => (none, decodeNode ι w (cs.toList.map (es.getD · (none, none))))
  return (es.getD g.root (none, none)).2

/-! ## Claims -/

/-- Some program with property `R` has a concrete tree with digest `D`. -/
def ConcreteProgram [Encodable ι] (R : Stmt ι w → Prop) (D : ℕ) : Prop :=
  ∃ t, (∃ c : Stmt ι w, c.tree = t ∧ R c) ∧ ConcreteTree t D

/-- The tree read back from a proof of `ConcreteProgram R D` decodes to a program with
property `R`: the tree is some program's, and decoding inverts the encoding. -/
theorem ConcreteProgram.extract [Encodable ι] {R : Stmt ι w → Prop} {t : Tree}
    (h : ∃ c : Stmt ι w, c.tree = t ∧ R c) : ∃ c, Stmt.ofTree? ι w t = some c ∧ R c := by
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨c, Stmt.ofTree?_tree c, hc⟩

/-- **A concrete runtime claim.** The program `c` meets the verifier's specification `Sp` (its
interface, implementation, cost model, inputs, pre- and postcondition, and each selected time
and memory bound, `Spec.Holds`), and its tree has digest `D`: `Runtime` plus Concrete.

Why the program was computed: with `D` a numeral, `ConcreteTree c.tree D` includes
`Typical D`, so it is proved only by computing SHA3 of a tree: the kernel evaluates `c.tree`,
or the proof starts from another program whose digest was computed. The latter is `c` unless
SHA3 has a collision, as the encoding is injective (`Stmt.tree_injective`). Either way a program
with digest `D` was computed in the build, whatever term names `c`.

What it guarantees: when `#check_runtime` accepts a theorem `claim D`, for a claim the verifier
defined as `ConcreteRuntime Sp c`, that one program `c` meets every bound `Sp` selects and was
computed in the build. Because `Sp` fixes one implementation and one pre- and postcondition for
all bounds, they are about the same executions under the same law, and with both selected
they recombine into one `ProbTriple` (`Spec.Holds.probTriple`).

What it does not guarantee: anything `Sp` does not say. The verifier owns `Sp` and `c`'s name
and must name the expected claim itself. `ConcreteProgram R` with a free `R` guarantees exactly
`R`: a predicate that bounds the time of another program, or that states a time bound and a
memory bound against two different implementations or contradictory postconditions, is
accepted when true (the review findings recorded in `docs/concrete-programs.md`); `Spec` is
what ties the bounds to one program and one execution law. -/
def ConcreteRuntime [Encodable ι] (Sp : Spec ι w) (c : Stmt ι w) (D : ℕ) : Prop :=
  Runtime Sp c ∧ ConcreteTree c.tree D

/-- A concrete runtime claim is a runtime claim. -/
theorem ConcreteRuntime.runtime [Encodable ι] {Sp : Spec ι w} {c : Stmt ι w} {D : ℕ}
    (h : ConcreteRuntime Sp c D) : Runtime Sp c :=
  h.1

/-- A concrete runtime claim gives the claim that names only the digest. -/
theorem ConcreteRuntime.program [Encodable ι] {Sp : Spec ι w} {c : Stmt ι w} {D : ℕ}
    (h : ConcreteRuntime Sp c D) : ConcreteProgram Sp.Holds D :=
  ⟨c.tree, ⟨c, rfl, h.1⟩, h.2⟩

/-! ## Checking a runtime claim -/

namespace Check

open Lean Elab Command Meta

/-- Unfold `e`, at any transparency and with smart unfolding off, until its head is
`ConcreteRuntime` with all its arguments. -/
partial def unfoldRuntime (e : Expr) : MetaM Expr :=
  withOptions (·.setBool `smartUnfolding false) (go e)
where
  go (e : Expr) : MetaM Expr := do
    let e ← whnfCore e
    if e.isAppOfArity ``ConcreteRuntime 6 then return e
    match ← withTransparency .all (unfoldDefinition? e) with
    | some e => go e
    | none => throwError "the claim is not `ConcreteRuntime Sp c D`:{Witness.shown e}"

/-- Check that the theorem `decl` proves `claim D` with `D` a numeral, using only the standard
axioms, and that `claim D` is `ConcreteRuntime Sp c D`. Returns `D` and `c`. `claim` must be
closed. -/
def check (decl : Name) (claim : Expr) : MetaM (Nat × Expr) := do
  let some info := (← getEnv).find? decl
    | throwError "`{decl}` not found"
  let .thmInfo _ := info
    | throwError "`{decl}` is not a theorem"
  for ax in ← collectAxioms decl do
    unless Concrete.Check.allowedAxioms.contains ax do
      throwError "`{decl}` depends on the axiom `{ax}`"
  let .app f dE := info.type
    | throwError "`{decl}` does not prove the expected claim:{Witness.shown info.type}"
  unless f == claim do
    throwError "`{decl}` does not prove the expected claim:{Witness.shown info.type}"
  let some d := Concrete.Check.numeral? dE
    | throwError "the digest in `{decl}` is not a numeral:{Witness.shown dE}"
  let e ← unfoldRuntime info.type
  unless e.appArg! == dE do
    throwError "the claim is not `ConcreteRuntime Sp c D`:{Witness.shown e}"
  return (d, e.appFn!.appArg!)

/-- `#check_runtime thm : claim` runs `check` with `claim` elaborated here. -/
elab "#check_runtime " id:ident " : " claim:term : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let claim ← liftTermElabM do
    let e ← Term.elabTerm claim (some (.forallE `D (.const ``Nat []) (.sort .zero) .default))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar || e.hasFVar then throwError "the claim must be closed"
    return e
  let (d, c) ← liftTermElabM <| check decl claim
  logInfo m!"accepted: `{decl}`: `{c}` meets the specification, digest {Witness.hexDigest d}"

end Check

end Caliper
