import Lean
import Concrete.Basic

/-!
# Witnesses written as terms

A claim `∃ t, P t ∧ ConcreteTree t D` is accepted only when its proof is `Exists.intro _ _ W _`
with `W` written out: a *witness term*, built only from

* `Concrete.Tree.leaf`, `Concrete.Tree.node`,
* `List.nil.{0}` and `List.cons.{0}` at the types `Concrete.Tree` and `Concrete.Byte`,
* bytes `BitVec.ofNat 8 n` with `8` and `n < 256` raw literals,

* a *named witness*: a `Tree` definition whose value is itself a witness term. Registering it
  with `concrete_witness` proves its digest once, as `n.concrete`, so that `concrete_tree` does
  not hash it again. `#check_claim` does not trust the registry: it reads every named witness a
  claim refers to from its definition (`readWitness`), once each.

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

/-! ## Named witnesses -/

/-- The registered named witnesses and their digests, for proving digests (`concrete_tree`).
Written only by `register`; `#check_claim` does not read it. -/
private initialize witnessExt : SimplePersistentEnvExtension (Name × Nat) (NameMap Nat) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, d) => m.insert n d
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, d) => m.insert n d) m) {} }

/-- The theorem `ConcreteTree n D` proved when `n` is registered. -/
def concreteThm (n : Name) : Name := n ++ `concrete

/-- The digest of the named witness `n`: registered, with its theorem `ConcreteTree n D` in the
environment. -/
def namedDigest? (env : Environment) (n : Name) : Option Nat := do
  let d ← (witnessExt.getState env).find? n
  let info ← env.find? (concreteThm n)
  guard (info.type == mkApp2 (mkConst ``ConcreteTree) (mkConst n) (mkNatLit d))
  return d

/-! ## Directed acyclic graphs -/

/-- A node of a `Dag`; children are indices of earlier nodes. A reference stands for the tree
of a named witness, which is read from its own definition. -/
inductive Node where
  | leaf (bytes : List Byte)
  | node (children : Array Nat)
  | ref (name : Name)
  deriving Inhabited, BEq, Hashable

/-- A tree with each distinct subtree stored once. The root is the last node. -/
structure Dag where
  nodes : Array Node := #[]
  digests : Array Nat := #[]
  deriving Inhabited

def Dag.root (g : Dag) : Nat := g.nodes.size - 1

def Dag.digest (g : Dag) : Nat := g.digests[g.root]!

/-- The number of leaves of the expanded tree, counting a reference as one. -/
def Dag.leaves (g : Dag) : Nat := Id.run do
  let mut n : Array Nat := #[]
  for x in g.nodes do
    n := n.push <| match x with
      | .leaf _ | .ref _ => 1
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

private partial def readTree (refs : Name → Option Nat) (e : Expr) :
    StateT ReadState (Except String) Nat := do
  if let some i := (← get).byAddr[addr e]? then return i
  let x ← match e.consumeMData with
    | .const n [] =>
      if (refs n).isSome then pure (Node.ref n) else throw s!"`{n}` is not a named witness"
    | .app (.const ``Concrete.Tree.leaf []) bs =>
      let xs ← readList byteTy bs
      let some bytes := xs.mapM byte? | throw "a byte is not `BitVec.ofNat 8 n`"
      pure (Node.leaf bytes)
    | .app (.const ``Concrete.Tree.node []) cs =>
      pure (Node.node (← (← readList treeTy cs).mapM (readTree refs)).toArray)
    | _ => throw "not a witness term"
  let s ← get
  let i ← match s.byNode[x]? with
    | some i => pure i
    | none =>
      let d := match x with
        | .leaf bs => (Tree.leaf bs).digest
        | .node cs => nodeDigest (cs.toList.map (s.dag.digests[·]!))
        | .ref n => (refs n).getD 0
      let i := s.dag.nodes.size
      set { s with byNode := s.byNode.insert x i,
                   dag := { nodes := s.dag.nodes.push x, digests := s.dag.digests.push d } }
      pure i
  modify fun s => { s with byAddr := s.byAddr.insert (addr e) i }
  return i

/-- Read a witness term as a `Dag`, merging equal subtrees and computing every digest. A named
witness `n` with `refs n = some d` is read as a reference with digest `d`. -/
def readDag (e : Expr) (refs : Name → Option Nat := fun _ => none) : Except String Dag :=
  (·.2.dag) <$> (readTree refs e).run {}

/-- The constants of `e` that are `Tree` definitions: the named witnesses a witness term may
refer to. -/
def treeConsts (env : Environment) (e : Expr) : Array Name :=
  e.getUsedConstants.filter fun c => match env.find? c with
    | some (.defnInfo i) => i.type == treeTy
    | _ => false

/-- Read the named witness `n` as a `Dag`, after reading each named witness its value refers to,
each once (memoized in the state). `n` must be a `Tree` definition without universe parameters
whose value is a witness term; its digest is computed from that value. The registry is not
consulted, so a reference is accepted only when its definition is written out, whatever
extension state the environment carries. -/
partial def readNamed (env : Environment) (n : Name) :
    StateT (NameMap Dag) (Except String) Dag := do
  if let some g := (← get).find? n then return g
  let some (.defnInfo info) := env.find? n | throw s!"`{n}` is not a named witness"
  unless info.type == treeTy && info.levelParams.isEmpty do
    throw s!"`{n}` is not a named witness"
  for c in treeConsts env info.value do discard <| readNamed env c
  let m ← get
  let g ← match readDag info.value (fun c => (m.find? c).map (·.digest)) with
    | .ok g => pure g
    | .error msg => throw s!"`{n}` is not written out: {msg}"
  modify (·.insert n g)
  return g

/-- Read a witness term as a `Dag`, reading each named witness it refers to from its definition
(`readNamed`), not from the registry. Returns the named witnesses' `Dag`s too. -/
def readWitness (env : Environment) (e : Expr) : Except String (Dag × NameMap Dag) := do
  let ((), m) ← (treeConsts env e).forM (fun c => discard (readNamed env c)) |>.run {}
  let g ← readDag e fun c => (m.find? c).map (·.digest)
  return (g, m)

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
        | .ref n => (0, mkConst n) -- not built from a `Tree`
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
    | .const n [] => do
      let some d := namedDigest? (← getEnv) n | throwError "`{n}` is not a named witness"
      pure (d, mkConst (concreteThm n))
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

/-! ## Registering named witnesses -/

/-- Register the definition `n : Tree`, whose value must be a witness term: read it, prove
`ConcreteTree n D` as `n.concrete`, and record the digest. Named witnesses in the value are not
read again, so the cost is in the distinct objects of the value alone. -/
def register (n : Name) : MetaM Nat := do
  let .defnInfo info ← getConstInfo n | throwError "`{n}` is not a definition"
  unless info.type == treeTy && info.levelParams.isEmpty do throwError "`{n}` is not a `Tree`"
  let env ← getEnv
  let g ← match readDag info.value (namedDigest? env) with
    | .ok g => pure g
    | .error msg => throwError "`{n}` is not a witness term: {msg}"
  let (d, p) ← (prove info.value).run' {}
  unless d == g.digest do throwError "`{n}`: digests disagree"
  -- Checked now, not in the background, so that a failure stops the registration.
  withOptions (Elab.async.set · false) <| addDecl <| .thmDecl {
    name := concreteThm n, levelParams := []
    type := mkApp2 (mkConst ``ConcreteTree) (mkConst n) (mkNatLit d), value := p }
  modifyEnv (witnessExt.addEntry · (n, d))
  return d

/-- `concrete_witness n` registers the definition `n : Tree` as a named witness. -/
elab "concrete_witness " id:ident : command => Command.liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let d ← register n
  logInfo m!"`{n}` is a named witness with digest {d}"

end Concrete.Witness
