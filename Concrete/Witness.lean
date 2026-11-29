import Lean
import Concrete.Basic

/-!
# Witnesses written as terms

A claim `∃ t, P t ∧ ConcreteTree t D` is accepted only when its proof is `Exists.intro _ _ W _`
with `W` written out: a *witness term*, built only from

* `Concrete.Tree.leaf`, `Concrete.Tree.node`,
* `List.nil.{0}` and `List.cons.{0}` at the types `Concrete.Tree` and `Concrete.Byte`,
* bytes `BitVec.ofNat 8 n` with `8` and `n < 256` raw literals,

or, for a number, a numeral. Identical subterms may be the same object, so a tree with
exponentially many leaves can be a small term. `extract` reads the term back as a `Dag`,
visiting each tree object once, so in time polynomial in the number of distinct objects; `witness%` builds such a term from a tree computed by
compiled code, and `concrete_tree` proves its digest with one evaluation per distinct node.
-/

namespace Concrete.Witness

open Lean Meta Elab Tactic

/-! ## Pointers -/

private unsafe def addrImpl {α : Type} (a : α) : USize := ptrAddrUnsafe a

/-- The address of an object. Only used as a memo key while the object is alive. -/
@[implemented_by addrImpl]
opaque addr {α : Type} (a : α) : USize

/-! ## Witness terms -/

def treeTy : Expr := mkConst ``Concrete.Tree
def byteTy : Expr := mkConst ``Concrete.Byte

def byteExpr (b : Byte) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 8) (mkRawNatLit b.toNat)

def listExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [.zero]) ty x l)
    (mkApp (mkConst ``List.nil [.zero]) ty)

def byte? (e : Expr) : Option Byte :=
  match e.consumeMData with
  | .app (.app (.const ``BitVec.ofNat []) (.lit (.natVal 8))) (.lit (.natVal n)) =>
    if n < 256 then some (BitVec.ofNat 8 n) else none
  | _ => none

/-- The elements of a list term at type `ty`. -/
partial def list? (ty : Expr) : Expr → Option (List Expr)
  | .app (.const ``List.nil [.zero]) t => if t == ty then some [] else none
  | .app (.app (.app (.const ``List.cons [.zero]) t) x) xs =>
    if t == ty then (x :: ·) <$> list? ty xs else none
  | _ => none

/-- Whether `e`, written out without sharing, has at most `n` nodes, counting universe levels.
Stops after `n` steps. -/
def fitsIn (n : Nat) (e : Expr) : Bool :=
  (go e n).isSome
where
  go (e : Expr) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      match e with
      | .app f a => go f fuel >>= go a
      | .lam _ t b _ | .forallE _ t b _ => go t fuel >>= go b
      | .letE _ t v b _ => go t fuel >>= go v >>= go b
      | .mdata _ b | .proj _ _ b => go b fuel
      | .sort u => level u fuel
      | .const _ us => us.foldlM (fun fuel u => level u fuel) fuel
      | _ => some fuel
  level (u : Level) : Nat → Option Nat
    | 0 => none
    | fuel + 1 =>
      match u with
      | .succ u => level u fuel
      | .max u v | .imax u v => level u fuel >>= level v
      | _ => some fuel

/-- A submitted term for an error message. Written out, a term of a few shared objects can be
exponentially long, so only small terms are printed. -/
def shown (e : Expr) : MessageData :=
  if fitsIn 1000 e then indentExpr e else m!" (too large to print)"

/-! ## Directed acyclic graphs -/

/-- A node of a `Dag`; children are indices of earlier nodes. -/
inductive Node where
  | leaf (bytes : List Byte)
  | node (children : Array Nat)
  deriving Inhabited, BEq, Hashable

/-- A tree with each distinct subtree stored once. The root is the last node. -/
structure Dag where
  nodes : Array Node := #[]
  digests : Array Nat := #[]
  deriving Inhabited

def Dag.root (g : Dag) : Nat := g.nodes.size - 1

def Dag.digest (g : Dag) : Nat := g.digests[g.root]!

/-- The number of leaves of the expanded tree. -/
def Dag.leaves (g : Dag) : Nat := Id.run do
  let mut n : Array Nat := #[]
  for x in g.nodes do
    n := n.push <| match x with
      | .leaf _ => 1
      | .node cs => cs.foldl (fun s i => s + n[i]!) 0
  return n[g.root]!

private structure ReadState where
  byAddr : Std.HashMap USize Nat := {}
  byNode : Std.HashMap Node Nat := {}
  dag : Dag := {}

/-- The elements of a list term at type `ty`. Lists may share tails, as Lean shares equal
subterms of a stored proof; a shared tail is read again for each list containing it, which costs
at most the number of tree objects times the number of cells. -/
private partial def readList (ty : Expr) (e : Expr) : Except String (List Expr) :=
  match e.consumeMData with
  | .app (.const ``List.nil [.zero]) t =>
    if t == ty then pure [] else throw "a list has the wrong type"
  | .app (.app (.app (.const ``List.cons [.zero]) t) x) xs =>
    if t == ty then (x :: ·) <$> readList ty xs else throw "a list has the wrong type"
  | _ => throw "not a list"

private partial def readTree (e : Expr) : StateT ReadState (Except String) Nat := do
  if let some i := (← get).byAddr[addr e]? then return i
  let x ← match e.consumeMData with
    | .app (.const ``Concrete.Tree.leaf []) bs =>
      let xs ← readList byteTy bs
      let some bytes := xs.mapM byte? | throw "a byte is not `BitVec.ofNat 8 n`"
      pure (Node.leaf bytes)
    | .app (.const ``Concrete.Tree.node []) cs =>
      pure (Node.node (← (← readList treeTy cs).mapM readTree).toArray)
    | _ => throw "not a witness term"
  let s ← get
  let i ← match s.byNode[x]? with
    | some i => pure i
    | none =>
      let d := match x with
        | .leaf bs => (Tree.leaf bs).digest
        | .node cs => nodeDigest (cs.toList.map (s.dag.digests[·]!))
      let i := s.dag.nodes.size
      set { s with byNode := s.byNode.insert x i,
                   dag := { nodes := s.dag.nodes.push x, digests := s.dag.digests.push d } }
      pure i
  modify fun s => { s with byAddr := s.byAddr.insert (addr e) i }
  return i

/-- Read a witness term as a `Dag`, merging equal subtrees and computing every digest. -/
def readDag (e : Expr) : Except String Dag :=
  (·.2.dag) <$> (readTree e).run {}

/-! ## Building witness terms -/

private structure BuildState where
  byAddr : Std.HashMap USize Nat := {}
  byNode : Std.HashMap Node Nat := {}
  /-- The digest and term of each distinct subtree. -/
  terms : Array (Nat × Expr) := #[]

private partial def build (t : Tree) : StateM BuildState Nat := do
  if let some i := (← get).byAddr[addr t]? then return i
  let x ← match t with
    | .leaf bs => pure (Node.leaf bs)
    | .node cs => do pure (Node.node (← cs.mapM build).toArray)
  let s ← get
  let i ← match s.byNode[x]? with
    | some i => pure i
    | none =>
      let r := match x with
        | .leaf bs => ((Tree.leaf bs).digest,
            mkApp (mkConst ``Concrete.Tree.leaf) (listExpr byteTy (bs.map byteExpr)))
        | .node cs => (nodeDigest (cs.toList.map (s.terms[·]!.1)),
            mkApp (mkConst ``Concrete.Tree.node) (listExpr treeTy (cs.toList.map (s.terms[·]!.2))))
      set { s with byNode := s.byNode.insert x s.terms.size, terms := s.terms.push r }
      pure s.terms.size
  modify fun s => { s with byAddr := s.byAddr.insert (addr t) i }
  return i

/-- A witness term for `t`, with one object per distinct subtree. Subtrees are visited once
per object of `t`, so `t` should share its repeated subtrees. -/
def toWitness (t : Tree) : Expr :=
  let (i, s) := (build t).run {}
  s.terms[i]!.2

private unsafe def evalTreeImpl (e : Expr) : MetaM Tree := evalExpr Tree treeTy e

@[implemented_by evalTreeImpl]
private opaque evalTree (e : Expr) : MetaM Tree

/-- `witness% t` evaluates the tree `t` with compiled code and elaborates to its witness term. -/
elab "witness% " t:term : term => do
  let e ← Term.elabTermEnsuringType t treeTy
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then throwError "`witness%` needs a closed tree"
  return toWitness (← evalTree e)

/-! ## Proving digests -/

private partial def prove (e : Expr) : StateT (Std.HashMap USize (Nat × Expr)) MetaM (Nat × Expr) := do
  if let some r := (← get)[addr e]? then return r
  let r ← match e.consumeMData with
    | .app (.const ``Concrete.Tree.leaf []) bs => do
      let some xs := list? byteTy bs | throwError "a leaf is not a list of bytes"
      let some bytes := xs.mapM byte? | throwError "a byte is not `BitVec.ofNat 8 n`"
      let d := (Tree.leaf bytes).digest
      pure (d, ← mkDecideProof (mkApp2 (mkConst ``ConcreteTree) e (mkNatLit d)))
    | .app (.const ``Concrete.Tree.node []) cs => do
      let (ds, dsE, h) ← proveList cs
      let d := nodeDigest ds
      let hd ← mkDecideProof (← mkEq (mkApp (mkConst ``nodeDigest) dsE) (mkNatLit d))
      pure (d, mkAppN (mkConst ``ConcreteTree.node) #[cs, dsE, mkNatLit d, h, hd])
    | _ => throwError "not a witness term:{shown e}"
  modify (·.insert (addr e) r)
  return r
where
  /-- Digests of a list of trees, the list of their numerals, and `AllConcrete`. -/
  proveList (l : Expr) : StateT (Std.HashMap USize (Nat × Expr)) MetaM (List Nat × Expr × Expr) := do
    let natTy := mkConst ``Nat
    match l.consumeMData with
    | .app (.const ``List.nil [.zero]) _ =>
      return ([], mkApp (mkConst ``List.nil [.zero]) natTy, mkConst ``AllConcrete.nil)
    | .app (.app (.app (.const ``List.cons [.zero]) _) x) xs =>
      let (d, h) ← prove x
      let (ds, dsE, hs) ← proveList xs
      let dsE' := mkApp3 (mkConst ``List.cons [.zero]) natTy (mkNatLit d) dsE
      return (d :: ds, dsE', mkAppN (mkConst ``AllConcrete.cons) #[x, xs, mkNatLit d, dsE, h, hs])
    | _ => throwError "the children are not a list of trees"

/-- Prove `ConcreteTree W D` for a witness term `W`, with one hash evaluation per distinct
object of `W`. -/
elab "concrete_tree" : tactic => liftMetaFinishingTactic fun g => do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let_expr ConcreteTree w D := ty | throwError "the goal is not `ConcreteTree W D`"
  let (d, p) ← (prove w).run' {}
  unless ← isDefEq D (mkNatLit d) do throwError "the digest of the witness is {d}"
  g.assign p

end Concrete.Witness
