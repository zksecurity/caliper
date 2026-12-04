import CaliperConcrete.Program

/-!
# Named programs

`concrete_program p`, for a definition `p : Stmt ι w` with `[Encodable ι]`, writes `p`'s tree
out once as the named witness `p.witness` (registered with Concrete), and proves
`p.witness_eq : p.tree = p.witness` and `p.witness.concrete : ConcreteTree p.witness D`. A claim
about `p` then uses `p.witness` as its witness.

A program that mentions an earlier named program `q` (as the constant `q`) refers to
`q.witness` instead of writing `q` out again: neither the encoder, nor the kernel, nor
`#check_claim` reads, hashes or evaluates `q` again, so the cost of naming `p` is in `p`'s own
code. The kernel checks `(G x).tree = F x.tree` for an opaque `x : Stmt ι w`, where `p` is
`G q` and `F` is the written-out tree of `p` with a hole for `q`, then substitutes
`q.witness_eq`. If `G` inspects its argument, that check fails, and `q` must be inlined (not
named) in `p`.

Within one program, the encoder works on the evaluated `Stmt` value and visits each object
once, merging equal subtrees, so a program built with sharing is encoded in time linear in its
distinct objects.

## The evaluator, and ports

`G` is evaluated with compiled code, at its own port type `ι`: the program value is not renamed
(a renaming `c.mapO encode` would rebuild the program, losing its sharing and costing its
expanded size). The encoder reads the value through the runtime type `Stmt ℕ 0`, which has the
same representation as every `Stmt ι w`: constructors do not depend on `ι` or `w`, a word is a
number at runtime, and a port is a field of the type parameter, stored boxed. The encoder never
inspects a port; it passes it to the compiled `Encodable.encode` of `ι`, evaluated alongside
`G`, which receives exactly the boxed value a well-typed call would. Holes are fresh objects
passed to `G` and recognised by address, as before the oracle machine, so no register, buffer or
port code is reserved for them: a program containing an instruction equal to a hole is encoded
as itself. Whatever the encoder produces, the kernel checks it against `Stmt.tree`.

The evaluator is `unsafe` (`evalExpr` at the erased type, behind `implemented_by`) and so is
the address function `Concrete.Witness.addr`. They are metaprogram code: no proof uses them,
and everything they produce is checked by the kernel (`p.witness_eq`) or by Concrete
(`p.witness.concrete`).
-/

namespace Caliper

open Concrete Lean Meta Elab

section Named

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
  share <| mkApp (mkConst ``Concrete.Tree.leaf)
    (Witness.listExpr Witness.byteTy ((natBytes n).map Witness.byteExpr))

private def nodeE (xs : List Expr) : StateM EncState Expr :=
  share <| mkApp (mkConst ``Concrete.Tree.node) (Witness.listExpr Witness.treeTy xs)

/-- The witness term of `c.tree`, visiting each object of `c` once, with `code` the port
encoding. Must agree with `Stmt.tree`; the kernel checks that it does. -/
private partial def encode {κ : Type} (code : κ → ℕ) (c : Stmt κ 0) : StateM EncState Expr := do
  if let some e := (← get).byAddr[Witness.addr c]? then return e
  let ns (xs : List ℕ) : StateM EncState (List Expr) := xs.mapM numE
  let e ← match c with
    | .skip => do nodeE (← ns [0])
    | .seq a b => do nodeE ((← numE 1) :: [← encode code a, ← encode code b])
    | .imm d v => do nodeE (← ns [2, d, v.toNat])
    | .query o dsts args => do nodeE (← ns ([3, code o, dsts.length] ++ dsts ++ args))
    | .mov d a => do nodeE (← ns [4, d, a])
    | .un op d a => do nodeE (← ns [5, op.index, d, a])
    | .bin op d a b => do nodeE (← ns [6, op.index, d, a, b])
    | .memResize b n => do nodeE (← ns [7, b, n])
    | .memResizeI b n => do nodeE (← ns [8, b, n.toNat])
    | .memLen d b => do nodeE (← ns [9, d, b])
    | .memLoad d b i => do nodeE (← ns [10, d, b, i])
    | .memStore b i s => do nodeE (← ns [11, b, i, s])
    | .ifNZ c t e => do nodeE [← numE 12, ← numE c, ← encode code t, ← encode code e]
    | .whileNZ g c b => do nodeE [← numE 13, ← encode code g, ← numE c, ← encode code b]
  modify fun s => { s with byAddr := s.byAddr.insert (Witness.addr c) e }
  return e

private unsafe def evalProgImpl (ty e : Expr) : MetaM (List (Stmt ℕ 0) → Stmt ℕ 0) :=
  evalExpr _ ty e

/-- Evaluate a program-valued function `List (Stmt ι w) → Stmt ι w` with compiled code, read
through the runtime type `Stmt ℕ 0` (see the module docstring). -/
@[implemented_by evalProgImpl]
private opaque evalProg (ty e : Expr) : MetaM (List (Stmt ℕ 0) → Stmt ℕ 0)

private unsafe def evalCodeImpl (ty e : Expr) : MetaM (ℕ → ℕ) :=
  evalExpr _ ty e

/-- Evaluate a port encoding `ι → ℕ` with compiled code, applied to ports read through
`Stmt ℕ 0` (see the module docstring). -/
@[implemented_by evalCodeImpl]
private opaque evalCode (ty e : Expr) : MetaM (ℕ → ℕ)

/-- Whether `q` is a named program: `q.witness` is a named witness and `q.witness_eq` exists. -/
def isNamedProgram (env : Environment) (q : Name) : Bool :=
  (Witness.namedDigest? env (q ++ `witness)).isSome && env.contains (q ++ `witness_eq)

/-- Name the program `p`: see the module docstring. Returns the digest. -/
def nameProgram (p : Name) : MetaM ℕ := do
  let .defnInfo info ← getConstInfo p | throwError "`{p}` is not a definition"
  unless info.levelParams.isEmpty do throwError "`{p}` has universe parameters"
  let stmtTy ← whnfR info.type
  let_expr Stmt ιE wE := stmtTy | throwError "`{p}` is not a `Stmt ι w`"
  let inst ← try synthInstance (← mkAppM ``Encodable #[ιE])
    catch _ => throwError "the port type `{ιE}` of `{p}` has no `Encodable` instance"
  let code ← evalCode (← mkArrow ιE (mkConst ``Nat)) (← mkAppOptM ``Encodable.encode #[ιE, inst])
  let env ← getEnv
  -- Named programs of `p`'s own type become holes; one of another type (another port type or
  -- width, e.g. under `mapO`) is evaluated and written out in place.
  let qs ← (info.value.getUsedConstants.filter (isNamedProgram env)).toList.eraseDups.toArray
    |>.filterM fun q => do isDefEq (← whnfR (← getConstInfo q).type) stmtTy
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
        mkApp4 (mkConst ``List.getD [0]) stmtTy l (mkNatLit i)
          (mkApp2 (mkConst ``Stmt.skip) ιE wE)
    let f ← evalProg (← mkArrow listTy stmtTy) H
    let holes := (List.range k).map fun i => (Stmt.memLen (2 ^ 80 + i) (2 ^ 80) : Stmt ℕ 0)
    let c := f holes
    -- The tree with a hole `bvar` for each named program.
    let seed := holes.zipIdx.foldl (init := {}) fun m (h, i) =>
      m.insert (Witness.addr h) (mkBVar (k - 1 - i))
    let F := (encode code c).run' { byAddr := seed }
    let wits := qs.map fun q => mkConst (q ++ `witness)
    let W := F.instantiateRev wits
    let wName := p ++ `witness
    -- Restored if the kernel refuses the tree: no witness, and no `witness_eq` left behind
    -- (a declaration the kernel refused would otherwise remain as an axiom).
    let env₀ ← getEnv
    addDecl <| .defnDecl {
      name := wName, levelParams := [], type := Witness.treeTy, value := W
      hints := .regular 0, safety := .safe }
    -- `∀ x, (G x).tree = F x.tree`, checked by the kernel with `x` opaque.
    let treeOf (e : Expr) := mkApp4 (mkConst ``Stmt.tree) ιE wE inst e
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
    catch _ =>
      setEnv env₀
      throwError "the kernel could not check the tree of `{p}`. A program it mentions \
      by name ({qs.toList}) may be inspected rather than placed in `{p}`; inline that program."
    Witness.register wName

/-- Define `n : Stmt ι w := value` and name it, as `concrete_program`. A generator builds a
large program in steps: each step defines its part, mentioning earlier parts by name, and its
cost is in its own code. -/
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

/-- What `Stmt.ofDagNamedEntry` has read and decoded so far, by name. -/
structure DecodeState (ι : Type) (w : ℕ) where
  dags : NameMap Witness.Dag := {}
  entries : NameMap (DagEntry ι w) := {}

/-- Decode a DAG's root entry, reading and decoding each named witness it refers to once
(memoized across calls). A named witness is read from its definition (`Witness.readNamed`), and
may be a number (a tag, a register) as well as a program. -/
partial def Stmt.ofDagNamedEntry (ι : Type) [Encodable ι] (w : ℕ) (g : Witness.Dag) :
    StateT (DecodeState ι w) MetaM (DagEntry ι w) := do
  let env ← getEnv
  for x in g.nodes do
    if let .ref n := x then
      unless (← get).entries.contains n do
        let (h, dags) ← match (Witness.readNamed env n).run (← get).dags with
          | .ok r => pure r
          | .error msg => throwError msg
        modify ({ · with dags })
        let e ← Stmt.ofDagNamedEntry ι w h
        modify fun s => { s with entries := s.entries.insert n e }
  let m := (← get).entries
  return Stmt.ofDagEntry ι w g fun n => (m.find? n).getD (none, none)

/-- Decode a claim's DAG as a program, decoding each named witness once (`Stmt.ofDagNamedEntry`).
As `Stmt.ofDag?`, it keeps the sharing. -/
def Stmt.ofDagNamed? (ι : Type) [Encodable ι] (w : ℕ) (g : Witness.Dag) :
    StateT (DecodeState ι w) MetaM (Option (Stmt ι w)) :=
  Prod.snd <$> Stmt.ofDagNamedEntry ι w g

end Named

end Caliper
