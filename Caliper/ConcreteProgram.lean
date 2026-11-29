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

`concrete_program p` writes the tree of a program `p` out once, as the named witness
`p.witness`, with `p.witness_eq : p.tree = p.witness`. A later program that mentions `p` refers to
`p.witness` rather than writing `p` again (see *Named programs*).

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
decode to one shared statement, so the cost is linear in the DAG, not in the expanded tree. A
reference to a named witness decodes to `refs` of its name. -/
def Stmt.ofDag? (w : ℕ) (g : Witness.Dag) (refs : Lean.Name → Option (Stmt w) := fun _ => none) :
    Option (Stmt w) := Id.run do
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
    | .ref n =>
      vals := vals.push none
      stmts := stmts.push (refs n)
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

/-! ## Named programs

`concrete_program p`, for a definition `p : Stmt w`, writes `p`'s tree out once as the named
witness `p.witness` (registered with Concrete), and proves `p.witness_eq : p.tree = p.witness`
and `p.witness.concrete : ConcreteTree p.witness D`. A claim about `p` then uses `p.witness` as
its witness.

A program that mentions an earlier named program `q` (as the constant `q`) refers to
`q.witness` instead of writing `q` out again: neither the encoder, nor the kernel, nor
`#check_claim` reads, hashes or evaluates `q` again, so the cost of naming `p` is in `p`'s own
code. The kernel checks `(G x).tree = F x.tree` for an opaque `x`, where `p` is `G q` and `F` is
the written-out tree of `p` with a hole for `q`, then substitutes `q.witness_eq`. If `G`
inspects its argument, that check fails, and `q` must be inlined (not named) in `p`.

Within one program, the encoder works on the evaluated `Stmt` value and visits each object once,
merging equal subtrees, so a program built with sharing is encoded in time linear in its
distinct objects. -/

section Named

open Lean Meta Elab

private structure EncState where
  /-- The witness term of each `Stmt` object visited, by address. -/
  byAddr : Std.HashMap USize Expr := {}
  /-- One object per distinct witness term. -/
  canon : Std.HashMap Expr Expr := {}

private def share (e : Expr) : StateM EncState Expr := do
  match (← get).canon[e]? with
  | some e' => return e'
  | none => modify (fun s => { s with canon := s.canon.insert e e }); return e

private def numE (n : ℕ) : StateM EncState Expr :=
  share <| mkApp (mkConst ``Concrete.Tree.leaf) (Witness.listExpr Witness.byteTy ((natBytes n).map Witness.byteExpr))

private def nodeE (xs : List Expr) : StateM EncState Expr :=
  share <| mkApp (mkConst ``Concrete.Tree.node) (Witness.listExpr Witness.treeTy xs)

/-- The witness term of `c.tree`, visiting each object of `c` once. Must agree with `Stmt.tree`;
the kernel checks that it does. -/
private partial def encode (c : Stmt w) : StateM EncState Expr := do
  if let some e := (← get).byAddr[Witness.addr c]? then return e
  let ns (xs : List ℕ) : StateM EncState (List Expr) := xs.mapM numE
  let e ← match c with
    | .skip => do nodeE (← ns [0])
    | .seq a b => do nodeE ((← numE 1) :: [← encode a, ← encode b])
    | .imm d v => do nodeE (← ns [2, d, v.toNat])
    | .rand d => do nodeE (← ns [3, d])
    | .mov d a => do nodeE (← ns [4, d, a])
    | .un op d a => do nodeE (← ns [5, op.index, d, a])
    | .bin op d a b => do nodeE (← ns [6, op.index, d, a, b])
    | .memResize b n => do nodeE (← ns [7, b, n])
    | .memResizeI b n => do nodeE (← ns [8, b, n.toNat])
    | .memLen d b => do nodeE (← ns [9, d, b])
    | .memLoad d b i => do nodeE (← ns [10, d, b, i])
    | .memStore b i s => do nodeE (← ns [11, b, i, s])
    | .ifNZ c t e => do nodeE [← numE 12, ← numE c, ← encode t, ← encode e]
    | .whileNZ g c b => do nodeE [← numE 13, ← encode g, ← numE c, ← encode b]
  modify fun s => { s with byAddr := s.byAddr.insert (Witness.addr c) e }
  return e

private unsafe def evalProgImpl (ty e : Expr) : MetaM (List (Stmt 0) → Stmt 0) :=
  evalExpr _ ty e

/-- Evaluate a program-valued function with compiled code. The width does not change the
runtime representation. -/
@[implemented_by evalProgImpl]
private opaque evalProg (ty e : Expr) : MetaM (List (Stmt 0) → Stmt 0)

/-- Whether `q` is a named program: `q.witness` is a named witness and `q.witness_eq` exists. -/
def isNamedProgram (env : Environment) (q : Name) : Bool :=
  (Witness.namedDigest? env (q ++ `witness)).isSome && env.contains (q ++ `witness_eq)

/-- Name the program `p`: see the section comment. Returns the digest. -/
def nameProgram (p : Name) : MetaM ℕ := do
  let .defnInfo info ← getConstInfo p | throwError "`{p}` is not a definition"
  unless info.levelParams.isEmpty do throwError "`{p}` has universe parameters"
  let stmtTy ← whnfR info.type
  let_expr Stmt wE := stmtTy | throwError "`{p}` is not a `Stmt w`"
  let env ← getEnv
  let qs := (info.value.getUsedConstants.filter (isNamedProgram env)).toList.eraseDups.toArray
  let k := qs.size
  withLocalDeclsDND (qs.map fun _ => (`x, stmtTy)) fun xs => do
    let body := info.value.replace fun
      | .const q _ => (qs.idxOf? q).map (xs[·]!)
      | _ => none
    let G ← mkLambdaFVars xs body
    -- `fun l => G l[0] … l[k-1]`, run on fresh objects standing for the named programs.
    let listTy := mkApp (mkConst ``List [0]) stmtTy
    let H ← withLocalDeclD `l listTy fun l => do
      mkLambdaFVars #[l] <| mkAppN G <| (List.range k).toArray.map fun i =>
        mkApp4 (mkConst ``List.getD [0]) stmtTy l (mkNatLit i) (mkApp (mkConst ``Stmt.skip) wE)
    let f ← evalProg (← mkArrow listTy stmtTy) H
    let holes := (List.range k).map fun i => (Stmt.rand (2 ^ 80 + i) : Stmt 0)
    let c := f holes
    -- The tree with a hole `bvar` for each named program.
    let seed := holes.zipIdx.foldl (init := {}) fun m (h, i) =>
      m.insert (Witness.addr h) (mkBVar (k - 1 - i))
    let F := (encode c).run' { byAddr := seed }
    let wits := qs.map fun q => mkConst (q ++ `witness)
    let W := F.instantiateRev wits
    let wName := p ++ `witness
    addDecl <| .defnDecl {
      name := wName, levelParams := [], type := Witness.treeTy, value := W
      hints := .regular 0, safety := .safe }
    -- `∀ x, (G x).tree = F x.tree`, checked by the kernel with `x` opaque.
    let treeOf (e : Expr) := mkApp2 (mkConst ``Stmt.tree) wE e
    let lhs := treeOf (mkAppN G xs)
    let rhs := F.instantiateRev (xs.map treeOf)
    let hG ← mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs))
    -- Substitute `q.witness_eq` for each hole.
    let P ← withLocalDeclsDND (qs.map fun _ => (`y, Witness.treeTy)) fun ys =>
      mkLambdaFVars ys (F.instantiateRev ys)
    let mut h2 ← mkEqRefl P
    for q in qs do
      h2 ← mkCongr h2 (mkConst (q ++ `witness_eq))
    let qsE := qs.map mkConst
    let h1 := mkAppN hG qsE
    let mid := F.instantiateRev (qsE.map treeOf)
    let proof := mkApp6 (mkConst ``Eq.trans [1]) Witness.treeTy (treeOf (mkAppN G qsE)) mid W h1 h2
    -- Checked now, not in the background, so that a failure stops the registration.
    try withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
        name := p ++ `witness_eq, levelParams := []
        type := ← mkEq (treeOf (mkConst p)) (mkConst wName), value := proof }
    catch _ => throwError "the kernel could not check the tree of `{p}`. A program it mentions \
      by name ({qs.toList}) may be inspected rather than placed in `{p}`; inline that program."
    Witness.register wName

/-- Define `n : Stmt w := value` and name it, as `concrete_program`. A generator builds a large
program in steps: each step defines its part, mentioning earlier parts by name, and its cost is in
its own code. -/
def defineProgram (n : Name) (value : Expr) : MetaM ℕ := do
  let type ← inferType value
  addDecl <| .defnDecl {
    name := n, levelParams := [], type, value, hints := .regular 0, safety := .safe }
  nameProgram n

/-- `concrete_program p` names the program `p`. -/
elab "concrete_program " id:ident : command => Command.liftTermElabM do
  let p ← realizeGlobalConstNoOverloadWithInfo id
  let d ← nameProgram p
  logInfo m!"`{p}` is written out as `{p ++ `witness}`, digest {d}"

/-- Decode a DAG, decoding each named witness it refers to once (memoized across calls). -/
partial def Stmt.ofDagNamed? (w : ℕ) (g : Witness.Dag) :
    StateT (NameMap (Option (Stmt w))) MetaM (Option (Stmt w)) := do
  for x in g.nodes do
    if let .ref n := x then
      unless (← get).contains n do
        let info ← getConstInfo n
        let .ok h := Witness.readDag info.value! (Witness.namedDigest? (← getEnv))
          | throwError "`{n}` is not a witness term"
        let c ← Stmt.ofDagNamed? w h
        modify (·.insert n c)
  let m ← get
  return Stmt.ofDag? w g fun n => (m.find? n).join

end Named

end Caliper
