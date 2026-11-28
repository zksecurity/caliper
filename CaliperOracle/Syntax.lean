import Caliper.Core

/-!
# Oracle interfaces, syntax and cost tables

The syntax layer of the oracle prototype (`feat/oracles`, design of record
`docs/design/oracles.md` §1). Caliper's `Stmt w` gains an oracle *port* type `ι`, and its one
randomized instruction `rand d` is replaced by the general call `query o dsts args`, which
sends the registers `args` to port `o` and writes the answer words into `dsts`.

* **Names are syntax.** Ports are values of `ι` in the program text, exactly like register
  and buffer names, so `UsesOnly`, `WellArity`, `Writes` and `Touches` are structural and
  decidable.
* **Interfaces are typed.** An `OSpec ι` gives each port its argument and answer arity in
  words. `ι` is a type parameter, so interfaces over sum types compose definitionally:
  `(S₁.sum S₂).comap Sum.inl = S₁` holds by `rfl` (`OSpec.sum_comap_inl`).
* **Prices are per port.** `OCost ι` is Caliper's `CostModel` plus one price per port,
  default 1, at least 1 under `OCost.Admissible`. Like every other entry of the table the
  price is a function of the instruction (its port) only, never of the machine state, the
  oracle state or the answer.
* **Cost honesty is per interface.** `OCost.AdmissibleFor C S k` adds `OCost.HonestFor`:
  each port's price pays for the `dom + cod` words it moves, at rate `k`. It holds at
  rate `K` for every admissible table over an interface of arity at most `K`
  (`OCost.Admissible.admissibleFor`); over an interface of unbounded arity the unit table
  is honest at no rate (`OCost.not_honestFor_unit_of_unbounded`).
* **The tape is one port.** `TapeOp`/`tapeSpec` is the old random tape as an interface
  (`rand : 0 → 1`); `Stmt.rand` is the derived instruction, generic over any `[HasTape ι]`.

The semantics (`Exec`, with transcripts and the arity premises) is in
`CaliperOracle/Exec.lean`.
-/

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι κ μ : Type} {w : ℕ}

/-! ## Interfaces -/

/-- An oracle interface: for each port, the number of argument words (`dom`) and of
answer words (`cod`). Arity is part of the interface so that one call moves a number of
words fixed by the interface, never by the program or the oracle. -/
structure OSpec (ι : Type) where
  /-- Argument arity, in words. -/
  dom : ι → ℕ
  /-- Answer arity, in words. -/
  cod : ι → ℕ

/-- Restrict an interface along a port map: the ports of `ι` inherit the arities of their
images. -/
def OSpec.comap (S : OSpec κ) (e : ι → κ) : OSpec ι := ⟨S.dom ∘ e, S.cod ∘ e⟩

/-- The disjoint union of two interfaces. -/
def OSpec.sum (S₁ : OSpec ι) (S₂ : OSpec κ) : OSpec (ι ⊕ κ) :=
  ⟨Sum.elim S₁.dom S₂.dom, Sum.elim S₁.cod S₂.cod⟩

/-- The interface with no ports (deterministic code). -/
def OSpec.empty : OSpec Empty := ⟨Empty.elim, Empty.elim⟩

/-- Every port moves at most `K` words per call (arguments plus answers). -/
def OSpec.MaxArity (S : OSpec ι) (K : ℕ) : Prop := ∀ o, S.dom o + S.cod o ≤ K

@[simp] theorem OSpec.comap_dom (S : OSpec κ) (e : ι → κ) (o : ι) :
    (S.comap e).dom o = S.dom (e o) := rfl

@[simp] theorem OSpec.comap_cod (S : OSpec κ) (e : ι → κ) (o : ι) :
    (S.comap e).cod o = S.cod (e o) := rfl

@[simp] theorem OSpec.sum_dom_inl (S₁ : OSpec ι) (S₂ : OSpec κ) (o : ι) :
    (S₁.sum S₂).dom (.inl o) = S₁.dom o := rfl

@[simp] theorem OSpec.sum_dom_inr (S₁ : OSpec ι) (S₂ : OSpec κ) (o : κ) :
    (S₁.sum S₂).dom (.inr o) = S₂.dom o := rfl

@[simp] theorem OSpec.sum_cod_inl (S₁ : OSpec ι) (S₂ : OSpec κ) (o : ι) :
    (S₁.sum S₂).cod (.inl o) = S₁.cod o := rfl

@[simp] theorem OSpec.sum_cod_inr (S₁ : OSpec ι) (S₂ : OSpec κ) (o : κ) :
    (S₁.sum S₂).cod (.inr o) = S₂.cod o := rfl

/-- The left summand of a sum interface is recovered definitionally. -/
theorem OSpec.sum_comap_inl (S₁ : OSpec ι) (S₂ : OSpec κ) :
    (S₁.sum S₂).comap Sum.inl = S₁ := rfl

/-- The right summand of a sum interface is recovered definitionally. -/
theorem OSpec.sum_comap_inr (S₁ : OSpec ι) (S₂ : OSpec κ) :
    (S₁.sum S₂).comap Sum.inr = S₂ := rfl

theorem OSpec.comap_id (S : OSpec ι) : S.comap id = S := rfl

theorem OSpec.comap_comap (S : OSpec μ) (f : κ → μ) (e : ι → κ) :
    (S.comap f).comap e = S.comap (f ∘ e) := rfl

/-- A bound on the arities survives restriction. -/
theorem OSpec.MaxArity.comap {S : OSpec κ} {K : ℕ} (h : S.MaxArity K) (e : ι → κ) :
    (S.comap e).MaxArity K := fun o => h (e o)

theorem OSpec.MaxArity.sum {S₁ : OSpec ι} {S₂ : OSpec κ} {K : ℕ} (h₁ : S₁.MaxArity K)
    (h₂ : S₂.MaxArity K) : (S₁.sum S₂).MaxArity K
  | .inl o => h₁ o
  | .inr o => h₂ o

theorem OSpec.MaxArity.mono {S : OSpec ι} {K K' : ℕ} (h : S.MaxArity K) (hK : K ≤ K') :
    S.MaxArity K' := fun o => (h o).trans hK

/-! ## The tape interface -/

/-- The single port of the random-tape interface. -/
inductive TapeOp where
  /-- Draw one word. -/
  | rand
deriving DecidableEq, Repr, Inhabited

/-- The tape interface: `rand` takes no argument and answers one word. -/
def tapeSpec : OSpec TapeOp := ⟨fun _ => 0, fun _ => 1⟩

@[simp] theorem tapeSpec_dom (o : TapeOp) : tapeSpec.dom o = 0 := rfl
@[simp] theorem tapeSpec_cod (o : TapeOp) : tapeSpec.cod o = 1 := rfl

/-! ## Syntax -/

/-- Statements over oracle ports `ι`: today's `Caliper.Stmt w` with `rand` replaced by
`query`. Every other constructor has the meaning, and the price, it has in `Caliper.Stmt`. -/
inductive Stmt (ι : Type) (w : ℕ) where
  /-- No-op. -/
  | skip
  /-- Sequencing, written `c₁ ;; c₂` (scoped notation). -/
  | seq (c₁ c₂ : Stmt ι w)
  /-- `d ← v` -/
  | imm (d : Reg) (v : Word w)
  /-- `dsts ← o(args)`: one oracle call. Sends the words in the registers `args` to port
  `o` and writes the answer words into `dsts`. Priced `C.query o`, memory-neutral. A call
  whose register lists do not match the interface, or whose `dsts` repeat a register, has
  no derivation (`Exec.query`): it faults. -/
  | query (o : ι) (dsts args : List Reg)
  /-- `d ← a` -/
  | mov (d a : Reg)
  /-- `d ← op a` -/
  | un (op : UnOp) (d a : Reg)
  /-- `d ← a op b` -/
  | bin (op : BinOp) (d a b : Reg)
  /-- `b ← alloc(regs n)`: dynamic reservation, as in `Caliper.Stmt.memAlloc`. -/
  | memAlloc (b : BufId) (n : Reg)
  /-- `b ← alloc(n)` with an immediate capacity, as in `Caliper.Stmt.memAllocI`. -/
  | memAllocI (b : BufId) (n : ℕ)
  /-- `free b` -/
  | memFree (b : BufId)
  /-- `d ← |b|` -/
  | memLen (d : Reg) (b : BufId)
  /-- `d ← b[i]`; requires `i < |b|`. -/
  | memLoad (d : Reg) (b : BufId) (i : Reg)
  /-- `b[i] ← src`; requires `i < |b|`. -/
  | memStore (b : BufId) (i src : Reg)
  /-- `b.push src`; requires free capacity. -/
  | memPush (b : BufId) (src : Reg)
  /-- `b.pop`; a no-op on an empty buffer. -/
  | memPop (b : BufId)
  | ifNZ (c : Reg) (thn els : Stmt ι w)
  /-- `guard; while (c ≠ 0) { body; guard }`, as in `Caliper.Stmt.whileNZ`. -/
  | whileNZ (guard : Stmt ι w) (c : Reg) (body : Stmt ι w)
deriving Repr, Inhabited, BEq, DecidableEq

/-- Sequencing. Scoped to `Caliper.Oracle` so that it does not compete with
`Caliper.Stmt.seq`'s global `;;`; with both in scope the two are disambiguated by type. -/
scoped infixr:60 " ;; " => Stmt.seq

/-! ## Renaming ports -/

/-- Rename ports along `e`: pure syntax, the functor action of `Stmt · w`. -/
def Stmt.mapO (e : ι → κ) : Stmt ι w → Stmt κ w
  | .skip => .skip
  | .seq a b => .seq (a.mapO e) (b.mapO e)
  | .imm d v => .imm d v
  | .query o dsts args => .query (e o) dsts args
  | .mov d a => .mov d a
  | .un op d a => .un op d a
  | .bin op d a b => .bin op d a b
  | .memAlloc b n => .memAlloc b n
  | .memAllocI b n => .memAllocI b n
  | .memFree b => .memFree b
  | .memLen d b => .memLen d b
  | .memLoad d b i => .memLoad d b i
  | .memStore b i src => .memStore b i src
  | .memPush b src => .memPush b src
  | .memPop b => .memPop b
  | .ifNZ c a b => .ifNZ c (a.mapO e) (b.mapO e)
  | .whileNZ g c b => .whileNZ (g.mapO e) c (b.mapO e)

@[simp] theorem Stmt.mapO_seq (e : ι → κ) (a b : Stmt ι w) :
    (Stmt.seq a b).mapO e = .seq (a.mapO e) (b.mapO e) := rfl

@[simp] theorem Stmt.mapO_query (e : ι → κ) (o : ι) (dsts args : List Reg) :
    (Stmt.query o dsts args : Stmt ι w).mapO e = .query (e o) dsts args := rfl

@[simp] theorem Stmt.mapO_ifNZ (e : ι → κ) (c : Reg) (a b : Stmt ι w) :
    (Stmt.ifNZ c a b).mapO e = .ifNZ c (a.mapO e) (b.mapO e) := rfl

@[simp] theorem Stmt.mapO_whileNZ (e : ι → κ) (g : Stmt ι w) (c : Reg) (b : Stmt ι w) :
    (Stmt.whileNZ g c b).mapO e = .whileNZ (g.mapO e) c (b.mapO e) := rfl

@[simp] theorem Stmt.mapO_id (c : Stmt ι w) : c.mapO id = c := by
  induction c <;> simp_all [Stmt.mapO]

@[simp] theorem Stmt.mapO_mapO (c : Stmt ι w) (e : ι → κ) (f : κ → μ) :
    (c.mapO e).mapO f = c.mapO (f ∘ e) := by
  induction c <;> simp_all [Stmt.mapO]

/-- Functoriality, in the `comp` form. -/
theorem Stmt.mapO_comp (e : ι → κ) (f : κ → μ) :
    Stmt.mapO (w := w) (f ∘ e) = Stmt.mapO f ∘ Stmt.mapO e := by
  funext c; simp

/-- Renaming along an injective map is injective. -/
theorem Stmt.mapO_injective {e : ι → κ} (he : Function.Injective e) :
    Function.Injective (Stmt.mapO (w := w) e) := by
  intro a
  induction a with
  | seq _ _ ih₁ ih₂ =>
    intro b h; cases b <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.seq.injEq] at h ⊢
    exact ⟨ih₁ h.1, ih₂ h.2⟩
  | ifNZ _ _ _ ih₁ ih₂ =>
    intro b h; cases b <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.ifNZ.injEq] at h ⊢
    exact ⟨h.1, ih₁ h.2.1, ih₂ h.2.2⟩
  | whileNZ _ _ _ ih₁ ih₂ =>
    intro b h; cases b <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.whileNZ.injEq] at h ⊢
    exact ⟨ih₁ h.1, h.2.1, ih₂ h.2.2⟩
  | _ => intro b h; cases b <;> simp_all [Stmt.mapO, he.eq_iff]

/-! ## Which ports a program calls -/

/-- `c.UsesOnly p`: every call site of `c` (reached or not) is at a port satisfying `p`.
Decidable for decidable `p`. Generalizes `Caliper.Stmt.RandomFree`. -/
def Stmt.UsesOnly (p : ι → Prop) : Stmt ι w → Prop
  | .query o _ _ => p o
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b => a.UsesOnly p ∧ b.UsesOnly p
  | _ => True

instance instDecidableUsesOnly (p : ι → Prop) [DecidablePred p] :
    ∀ c : Stmt ι w, Decidable (c.UsesOnly p)
  | .query o _ _ => inferInstanceAs (Decidable (p o))
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b =>
    have := instDecidableUsesOnly p a
    have := instDecidableUsesOnly p b
    inferInstanceAs (Decidable (_ ∧ _))
  | .skip | .imm .. | .mov .. | .un .. | .bin .. | .memAlloc .. | .memAllocI ..
    | .memFree .. | .memLen .. | .memLoad .. | .memStore .. | .memPush .. | .memPop .. =>
    inferInstanceAs (Decidable True)

/-- No call sites at all: the analogue of `Caliper.Stmt.RandomFree`. -/
abbrev Stmt.QueryFree (c : Stmt ι w) : Prop := c.UsesOnly (fun _ => False)

theorem Stmt.UsesOnly.mono {p q : ι → Prop} (hpq : ∀ o, p o → q o) :
    ∀ {c : Stmt ι w}, c.UsesOnly p → c.UsesOnly q
  | .query o _ _, h => hpq o h
  | .seq _ _, h | .ifNZ _ _ _, h | .whileNZ _ _ _, h =>
    ⟨Stmt.UsesOnly.mono hpq h.1, Stmt.UsesOnly.mono hpq h.2⟩
  | .skip, _ | .imm .., _ | .mov .., _ | .un .., _ | .bin .., _ | .memAlloc .., _
    | .memAllocI .., _ | .memFree .., _ | .memLen .., _ | .memLoad .., _
    | .memStore .., _ | .memPush .., _ | .memPop .., _ => trivial

/-- Query-free code uses only ports satisfying any predicate. -/
theorem Stmt.QueryFree.usesOnly {c : Stmt ι w} (h : c.QueryFree) (p : ι → Prop) :
    c.UsesOnly p :=
  h.mono fun _ hf => hf.elim

@[simp] theorem Stmt.usesOnly_mapO (e : ι → κ) (p : κ → Prop) (c : Stmt ι w) :
    (c.mapO e).UsesOnly p ↔ c.UsesOnly (p ∘ e) := by
  induction c <;> simp_all [Stmt.mapO, Stmt.UsesOnly]

/-- A renamed program calls only ports in the range of the renaming. -/
theorem Stmt.mapO_usesOnly_range (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).UsesOnly (· ∈ Set.range e) := by
  rw [Stmt.usesOnly_mapO]
  induction c <;> simp_all [Stmt.UsesOnly]

/-- Every port is a call site of nothing in `Stmt Empty w`. -/
theorem Stmt.queryFree_of_empty (c : Stmt Empty w) : c.QueryFree := by
  induction c with
  | query o => exact o.elim
  | _ => simp_all [Stmt.UsesOnly]

/-- Retype query-free code over the empty interface. -/
def Stmt.toEmpty : (c : Stmt ι w) → c.QueryFree → Stmt Empty w
  | .skip, _ => .skip
  | .seq a b, h => .seq (a.toEmpty h.1) (b.toEmpty h.2)
  | .imm d v, _ => .imm d v
  | .query _ _ _, h => h.elim
  | .mov d a, _ => .mov d a
  | .un op d a, _ => .un op d a
  | .bin op d a b, _ => .bin op d a b
  | .memAlloc b n, _ => .memAlloc b n
  | .memAllocI b n, _ => .memAllocI b n
  | .memFree b, _ => .memFree b
  | .memLen d b, _ => .memLen d b
  | .memLoad d b i, _ => .memLoad d b i
  | .memStore b i src, _ => .memStore b i src
  | .memPush b src, _ => .memPush b src
  | .memPop b, _ => .memPop b
  | .ifNZ c a b, h => .ifNZ c (a.toEmpty h.1) (b.toEmpty h.2)
  | .whileNZ g c b, h => .whileNZ (g.toEmpty h.1) c (b.toEmpty h.2)

/-- `toEmpty` loses nothing: renaming back along `Empty.elim` recovers the program. -/
@[simp] theorem Stmt.mapO_toEmpty {c : Stmt ι w} (h : c.QueryFree) :
    (c.toEmpty h).mapO Empty.elim = c := by
  induction c with
  | query => exact h.elim
  | seq _ _ ih₁ ih₂ | ifNZ _ _ _ ih₁ ih₂ | whileNZ _ _ _ ih₁ ih₂ =>
    simp only [Stmt.toEmpty, Stmt.mapO, ih₁, ih₂]
  | _ => rfl

/-- On `Stmt Empty w`, `toEmpty` is the identity. -/
@[simp] theorem Stmt.toEmpty_empty (c : Stmt Empty w) (h : c.QueryFree) : c.toEmpty h = c := by
  have := Stmt.mapO_toEmpty h
  rwa [show (Empty.elim : Empty → Empty) = id from funext fun o => o.elim,
    Stmt.mapO_id] at this

/-! ## Arity discipline -/

/-- `c.WellArity S`: every call site of `c` (reached or not) matches the interface: as
many argument registers as `S.dom o`, as many destination registers as `S.cod o`, and no
destination repeated. Decidable, so `decide` checks it on concrete code. A call violating
it has no `Exec` derivation; this is the static check that rules such faults out. -/
def Stmt.WellArity (S : OSpec ι) : Stmt ι w → Prop
  | .query o dsts args => args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b => a.WellArity S ∧ b.WellArity S
  | _ => True

instance instDecidableWellArity (S : OSpec ι) : ∀ c : Stmt ι w, Decidable (c.WellArity S)
  | .query .. => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b =>
    have := instDecidableWellArity S a
    have := instDecidableWellArity S b
    inferInstanceAs (Decidable (_ ∧ _))
  | .skip | .imm .. | .mov .. | .un .. | .bin .. | .memAlloc .. | .memAllocI ..
    | .memFree .. | .memLen .. | .memLoad .. | .memStore .. | .memPush .. | .memPop .. =>
    inferInstanceAs (Decidable True)

/-- Arity checking commutes with renaming: the renamed program is well-formed for the big
interface exactly when the original is for the restricted one. -/
@[simp] theorem Stmt.wellArity_mapO (S : OSpec κ) (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).WellArity S ↔ c.WellArity (S.comap e) := by
  induction c <;> simp_all [Stmt.mapO, Stmt.WellArity]

/-- Query-free code is well-formed for every interface. -/
theorem Stmt.QueryFree.wellArity {c : Stmt ι w} (h : c.QueryFree) (S : OSpec ι) :
    c.WellArity S := by
  induction c with
  | query => exact h.elim
  | seq _ _ ih₁ ih₂ | ifNZ _ _ _ ih₁ ih₂ | whileNZ _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | _ => trivial

/-! ## Framing: which registers and buffers a statement can touch -/

/-- `c.Writes r`: `c` may assign register `r`. A call writes its destination registers. -/
def Stmt.Writes : Stmt ι w → Reg → Prop
  | .skip, _ => False
  | .seq c₁ c₂, r => c₁.Writes r ∨ c₂.Writes r
  | .query _ dsts _, r => r ∈ dsts
  | .imm d _, r => r = d
  | .mov d _, r => r = d
  | .un _ d _, r => r = d
  | .bin _ d _ _, r => r = d
  | .memAlloc .., _ => False
  | .memAllocI .., _ => False
  | .memFree _, _ => False
  | .memLen d _, r => r = d
  | .memLoad d _ _, r => r = d
  | .memStore .., _ => False
  | .memPush .., _ => False
  | .memPop _, _ => False
  | .ifNZ _ t e, r => t.Writes r ∨ e.Writes r
  | .whileNZ g _ b, r => g.Writes r ∨ b.Writes r

/-- `c.Touches b`: `c` may modify buffer `b`. A call touches no buffer: oracle calls move
words through registers only. -/
def Stmt.Touches : Stmt ι w → BufId → Prop
  | .skip, _ => False
  | .seq c₁ c₂, b => c₁.Touches b ∨ c₂.Touches b
  | .memAlloc b' _, b => b = b'
  | .memAllocI b' _, b => b = b'
  | .memFree b', b => b = b'
  | .memStore b' _ _, b => b = b'
  | .memPush b' _, b => b = b'
  | .memPop b', b => b = b'
  | .ifNZ _ t e, b => t.Touches b ∨ e.Touches b
  | .whileNZ g _ bd, b => g.Touches b ∨ bd.Touches b
  | _, _ => False

instance instDecidableWrites : ∀ (c : Stmt ι w) (r : Reg), Decidable (c.Writes r)
  | .skip, _ => inferInstanceAs (Decidable False)
  | .seq c₁ c₂, r =>
    have := instDecidableWrites c₁ r
    have := instDecidableWrites c₂ r
    inferInstanceAs (Decidable (_ ∨ _))
  | .query _ dsts _, r => inferInstanceAs (Decidable (r ∈ dsts))
  | .imm d _, r => inferInstanceAs (Decidable (r = d))
  | .mov d _, r => inferInstanceAs (Decidable (r = d))
  | .un _ d _, r => inferInstanceAs (Decidable (r = d))
  | .bin _ d _ _, r => inferInstanceAs (Decidable (r = d))
  | .memAlloc .., _ => inferInstanceAs (Decidable False)
  | .memAllocI .., _ => inferInstanceAs (Decidable False)
  | .memFree _, _ => inferInstanceAs (Decidable False)
  | .memLen d _, r => inferInstanceAs (Decidable (r = d))
  | .memLoad d _ _, r => inferInstanceAs (Decidable (r = d))
  | .memStore .., _ => inferInstanceAs (Decidable False)
  | .memPush .., _ => inferInstanceAs (Decidable False)
  | .memPop _, _ => inferInstanceAs (Decidable False)
  | .ifNZ _ t e, r =>
    have := instDecidableWrites t r
    have := instDecidableWrites e r
    inferInstanceAs (Decidable (_ ∨ _))
  | .whileNZ g _ b, r =>
    have := instDecidableWrites g r
    have := instDecidableWrites b r
    inferInstanceAs (Decidable (_ ∨ _))

instance instDecidableTouches : ∀ (c : Stmt ι w) (b : BufId), Decidable (c.Touches b)
  | .skip, _ => inferInstanceAs (Decidable False)
  | .seq c₁ c₂, b =>
    have := instDecidableTouches c₁ b
    have := instDecidableTouches c₂ b
    inferInstanceAs (Decidable (_ ∨ _))
  | .query .., _ => inferInstanceAs (Decidable False)
  | .imm .., _ => inferInstanceAs (Decidable False)
  | .mov .., _ => inferInstanceAs (Decidable False)
  | .un .., _ => inferInstanceAs (Decidable False)
  | .bin .., _ => inferInstanceAs (Decidable False)
  | .memAlloc b' _, b => inferInstanceAs (Decidable (b = b'))
  | .memAllocI b' _, b => inferInstanceAs (Decidable (b = b'))
  | .memFree b', b => inferInstanceAs (Decidable (b = b'))
  | .memLen .., _ => inferInstanceAs (Decidable False)
  | .memLoad .., _ => inferInstanceAs (Decidable False)
  | .memStore b' _ _, b => inferInstanceAs (Decidable (b = b'))
  | .memPush b' _, b => inferInstanceAs (Decidable (b = b'))
  | .memPop b', b => inferInstanceAs (Decidable (b = b'))
  | .ifNZ _ t e, b =>
    have := instDecidableTouches t b
    have := instDecidableTouches e b
    inferInstanceAs (Decidable (_ ∨ _))
  | .whileNZ g _ bd, b =>
    have := instDecidableTouches g b
    have := instDecidableTouches bd b
    inferInstanceAs (Decidable (_ ∨ _))

@[simp] theorem Writes_skip (r : Reg) : (Stmt.skip (ι := ι) (w := w)).Writes r ↔ False :=
  Iff.rfl
@[simp] theorem Writes_seq (c₁ c₂ : Stmt ι w) (r : Reg) :
    (Stmt.seq c₁ c₂).Writes r ↔ c₁.Writes r ∨ c₂.Writes r := Iff.rfl
@[simp] theorem Writes_query (o : ι) (dsts args : List Reg) (r : Reg) :
    (Stmt.query (w := w) o dsts args).Writes r ↔ r ∈ dsts := Iff.rfl
@[simp] theorem Touches_skip (b : BufId) : (Stmt.skip (ι := ι) (w := w)).Touches b ↔ False :=
  Iff.rfl
@[simp] theorem Touches_seq (c₁ c₂ : Stmt ι w) (b : BufId) :
    (Stmt.seq c₁ c₂).Touches b ↔ c₁.Touches b ∨ c₂.Touches b := Iff.rfl
@[simp] theorem Touches_query (o : ι) (dsts args : List Reg) (b : BufId) :
    (Stmt.query (w := w) o dsts args).Touches b ↔ False := Iff.rfl

/-- Renaming ports changes no register footprint. -/
@[simp] theorem Stmt.writes_mapO (e : ι → κ) (c : Stmt ι w) (r : Reg) :
    (c.mapO e).Writes r ↔ c.Writes r := by
  induction c <;> simp_all [Stmt.mapO, Stmt.Writes]

/-- Renaming ports changes no buffer footprint. -/
@[simp] theorem Stmt.touches_mapO (e : ι → κ) (c : Stmt ι w) (b : BufId) :
    (c.mapO e).Touches b ↔ c.Touches b := by
  induction c <;> simp_all [Stmt.mapO, Stmt.Touches]

/-! ## Static shape and static time -/

/-- No `ifNZ`, no `whileNZ`, no dynamic `memAlloc`: the constructs whose time depends on
the state. A call is straight-line: its price `C.query o` is a function of the port. -/
def Stmt.Straight : Stmt ι w → Prop
  | .seq c₁ c₂ => c₁.Straight ∧ c₂.Straight
  | .memAlloc .. => False
  | .ifNZ .. => False
  | .whileNZ .. => False
  | _ => True

/-- No `whileNZ` and no dynamic `memAlloc`; `ifNZ` allowed with loop-free branches. -/
def Stmt.LoopFree : Stmt ι w → Prop
  | .seq c₁ c₂ => c₁.LoopFree ∧ c₂.LoopFree
  | .memAlloc .. => False
  | .ifNZ _ thn els => thn.LoopFree ∧ els.LoopFree
  | .whileNZ .. => False
  | _ => True

/-- No `memAlloc`/`memAllocI` anywhere. A call acquires no machine memory (oracle-held
state lives in the implementation, outside the machine's memory metric). -/
def Stmt.AllocFree : Stmt ι w → Prop
  | .seq c₁ c₂ => c₁.AllocFree ∧ c₂.AllocFree
  | .ifNZ _ t e => t.AllocFree ∧ e.AllocFree
  | .whileNZ g _ b => g.AllocFree ∧ b.AllocFree
  | .memAlloc .. => False
  | .memAllocI .. => False
  | _ => True

instance instDecidableStraight : ∀ c : Stmt ι w, Decidable c.Straight
  | .seq a b =>
    have := instDecidableStraight a
    have := instDecidableStraight b
    inferInstanceAs (Decidable (_ ∧ _))
  | .memAlloc .. | .ifNZ .. | .whileNZ .. => inferInstanceAs (Decidable False)
  | .skip | .imm .. | .query .. | .mov .. | .un .. | .bin .. | .memAllocI ..
    | .memFree .. | .memLen .. | .memLoad .. | .memStore .. | .memPush .. | .memPop .. =>
    inferInstanceAs (Decidable True)

instance instDecidableLoopFree : ∀ c : Stmt ι w, Decidable c.LoopFree
  | .seq a b | .ifNZ _ a b =>
    have := instDecidableLoopFree a
    have := instDecidableLoopFree b
    inferInstanceAs (Decidable (_ ∧ _))
  | .memAlloc .. | .whileNZ .. => inferInstanceAs (Decidable False)
  | .skip | .imm .. | .query .. | .mov .. | .un .. | .bin .. | .memAllocI ..
    | .memFree .. | .memLen .. | .memLoad .. | .memStore .. | .memPush .. | .memPop .. =>
    inferInstanceAs (Decidable True)

instance instDecidableAllocFree : ∀ c : Stmt ι w, Decidable c.AllocFree
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b =>
    have := instDecidableAllocFree a
    have := instDecidableAllocFree b
    inferInstanceAs (Decidable (_ ∧ _))
  | .memAlloc .. | .memAllocI .. => inferInstanceAs (Decidable False)
  | .skip | .imm .. | .query .. | .mov .. | .un .. | .bin ..
    | .memFree .. | .memLen .. | .memLoad .. | .memStore .. | .memPush .. | .memPop .. =>
    inferInstanceAs (Decidable True)

/-- Straight code is in particular loop-free. -/
theorem Stmt.Straight.loopFree {c : Stmt ι w} (h : c.Straight) : c.LoopFree := by
  induction c with
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | memAlloc | ifNZ | whileNZ => exact h.elim
  | _ => trivial

@[simp] theorem Stmt.straight_mapO (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).Straight ↔ c.Straight := by
  induction c <;> simp_all [Stmt.mapO, Stmt.Straight]

@[simp] theorem Stmt.loopFree_mapO (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).LoopFree ↔ c.LoopFree := by
  induction c <;> simp_all [Stmt.mapO, Stmt.LoopFree]

@[simp] theorem Stmt.allocFree_mapO (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).AllocFree ↔ c.AllocFree := by
  induction c <;> simp_all [Stmt.mapO, Stmt.AllocFree]

/-- A strict upper bound on every buffer name in `c` (`Caliper.Stmt.memBound`). -/
def Stmt.memBound : Stmt ι w → ℕ
  | .skip | .query .. | .imm .. | .mov .. | .un .. | .bin .. => 0
  | .seq c₁ c₂ => max c₁.memBound c₂.memBound
  | .memAlloc b _ => b + 1
  | .memAllocI b _ => b + 1
  | .memFree b => b + 1
  | .memLen _ b => b + 1
  | .memLoad _ b _ => b + 1
  | .memStore b _ _ => b + 1
  | .memPush b _ => b + 1
  | .memPop b => b + 1
  | .ifNZ _ thn els => max thn.memBound els.memBound
  | .whileNZ g _ body => max g.memBound body.memBound

theorem Stmt.touches_lt_memBound {c : Stmt ι w} {b : BufId} (h : c.Touches b) :
    b < c.memBound := by
  induction c with
  | seq _ _ ih₁ ih₂ | ifNZ _ _ _ ih₁ ih₂ | whileNZ _ _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact lt_of_lt_of_le (ih₁ h) (le_max_left _ _)
    · exact lt_of_lt_of_le (ih₂ h) (le_max_right _ _)
  | memAlloc _ _ | memAllocI _ _ | memFree _ | memStore _ _ _ | memPush _ _
  | memPop _ =>
    subst h; exact Nat.lt_succ_self _
  | _ => exact h.elim

/-! ## Cost tables -/

/-- Caliper's per-instruction cost table plus one price per oracle port, default 1 (one
unit per call). Every entry is a function of the instruction only: the port is syntax, so
nothing here can see the machine state, the oracle state or the answer. The inherited
`rand` field is vestigial (no instruction reads it); the old tape price survives through
`OCost.ofCost`. -/
structure OCost (ι : Type) extends CostModel where
  /-- Price of one call to each port. -/
  query : ι → ℕ := fun _ => 1

/-- Admissibility: Caliper's conditions on the base table, plus every port priced at
least one unit, so no call is free. This is a condition **per port**: it says nothing
about how many words a call moves, so over an interface with unboundedly many ports of
growing arity (a port family `n ↦ hash of n words`) it still admits unit prices. Cost
honesty for the words an oracle call moves is the interface-level
`OCost.AdmissibleFor`. -/
structure OCost.Admissible (C : OCost ι) : Prop where
  base : C.toCostModel.Admissible
  query : ∀ o, 1 ≤ C.query o

/-- Reprice a program over a sub-interface: ports of `ι` cost what their images cost. -/
def OCost.comap (C : OCost κ) (e : ι → κ) : OCost ι := { C with query := C.query ∘ e }

/-- The uniform table: every priced entry is 1, every port 1. -/
def OCost.unit : OCost ι := {}

/-- An old cost table as a tape-port table: a call to the tape costs what `rand` did. -/
def OCost.ofCost (C : CostModel) : OCost TapeOp := { C with query := fun _ => C.rand }

/-- Calibration honesty for large ports, at rate `k` words per unit: every port's price
pays for marshalling its arguments and answers. -/
def OCost.HonestFor (C : OCost ι) (S : OSpec ι) (k : ℕ) : Prop :=
  ∀ o, S.dom o + S.cod o ≤ k * C.query o

/-- **Admissibility for an interface, at marshalling rate `k`.** `OCost.Admissible`
plus `OCost.HonestFor S k`: every port's price pays for the `S.dom o + S.cod o` words a
call moves, at `k` words per unit. This is the condition under which a run's oracle
traffic is bounded by its running time (`Exec.words_le_time`,
`ProbTriple.expected_words_le`), so that no family of ports can hash `n` words for a
constant price. Every admissible table is admissible for an interface of bounded arity
`K` at rate `K` (`OCost.Admissible.admissibleFor`); an interface without an arity bound
needs prices growing with the arity. -/
structure OCost.AdmissibleFor (C : OCost ι) (S : OSpec ι) (k : ℕ) : Prop
    extends OCost.Admissible C where
  honest : C.HonestFor S k

/-- Under an arity bound `K`, any table charging at least one unit per call is honest at
rate `K`. -/
theorem OSpec.MaxArity.honestFor {S : OSpec ι} {K : ℕ} (hS : S.MaxArity K) {C : OCost ι}
    (hC : ∀ o, 1 ≤ C.query o) : C.HonestFor S K := fun o =>
  (hS o).trans (Nat.le_mul_of_pos_right K (hC o))

/-- Honesty at a rate survives raising the rate. -/
theorem OCost.HonestFor.mono {C : OCost ι} {S : OSpec ι} {k k' : ℕ} (h : C.HonestFor S k)
    (hk : k ≤ k') : C.HonestFor S k' := fun o =>
  (h o).trans (Nat.mul_le_mul_right _ hk)

/-- Honesty on a sum interface is honesty on both summands. -/
theorem OCost.HonestFor.sum {C : OCost (ι ⊕ κ)} {S₁ : OSpec ι} {S₂ : OSpec κ} {k : ℕ}
    (h₁ : (C.comap Sum.inl).HonestFor S₁ k) (h₂ : (C.comap Sum.inr).HonestFor S₂ k) :
    C.HonestFor (S₁.sum S₂) k
  | .inl o => h₁ o
  | .inr o => h₂ o

/-- An admissible table is admissible for every interface of bounded arity. -/
theorem OCost.Admissible.admissibleFor {C : OCost ι} (h : C.Admissible) {S : OSpec ι}
    {K : ℕ} (hS : S.MaxArity K) : C.AdmissibleFor S K :=
  ⟨h, hS.honestFor h.query⟩

theorem OCost.AdmissibleFor.mono {C : OCost ι} {S : OSpec ι} {k k' : ℕ}
    (h : C.AdmissibleFor S k) (hk : k ≤ k') : C.AdmissibleFor S k' :=
  ⟨h.toAdmissible, h.honest.mono hk⟩

/-- Over an interface without an arity bound no rate is honest for the unit table: the
per-port condition `OCost.Admissible` alone cannot rule out a unit-price port family. -/
theorem OCost.not_honestFor_unit_of_unbounded {S : OSpec ι}
    (hS : ∀ K, ¬ S.MaxArity K) (k : ℕ) : ¬ (OCost.unit : OCost ι).HonestFor S k := by
  intro h
  exact hS k fun o => by
    have := h o
    rwa [show (OCost.unit : OCost ι).query o = 1 from rfl, mul_one] at this

@[simp] theorem OCost.comap_query (C : OCost κ) (e : ι → κ) (o : ι) :
    (C.comap e).query o = C.query (e o) := rfl

@[simp] theorem OCost.comap_toCostModel (C : OCost κ) (e : ι → κ) :
    (C.comap e).toCostModel = C.toCostModel := rfl

theorem OCost.comap_id (C : OCost ι) : C.comap id = C := rfl

theorem OCost.comap_comap (C : OCost μ) (f : κ → μ) (e : ι → κ) :
    (C.comap f).comap e = C.comap (f ∘ e) := rfl

@[simp] theorem OCost.unit_query (o : ι) : (OCost.unit : OCost ι).query o = 1 := rfl

@[simp] theorem OCost.unit_toCostModel : (OCost.unit : OCost ι).toCostModel = CostModel.unit :=
  rfl

@[simp] theorem OCost.ofCost_query (C : CostModel) (o : TapeOp) :
    (OCost.ofCost C).query o = C.rand := rfl

@[simp] theorem OCost.ofCost_toCostModel (C : CostModel) :
    (OCost.ofCost C).toCostModel = C := rfl

theorem OCost.Admissible.comap {C : OCost κ} (h : C.Admissible) (e : ι → κ) :
    (C.comap e).Admissible :=
  ⟨h.base, fun o => h.query (e o)⟩

theorem OCost.unit_admissible : (OCost.unit : OCost ι).Admissible :=
  ⟨CostModel.unit.admissible, fun _ => le_rfl⟩

theorem OCost.ofCost_admissible {C : CostModel} (h : C.Admissible) :
    (OCost.ofCost C).Admissible :=
  ⟨h, fun _ => h.rand⟩

theorem OCost.HonestFor.comap {C : OCost κ} {S : OSpec κ} {k : ℕ} (h : C.HonestFor S k)
    (e : ι → κ) : (C.comap e).HonestFor (S.comap e) k := fun o => h (e o)

theorem OCost.AdmissibleFor.comap {C : OCost κ} {S : OSpec κ} {k : ℕ}
    (h : C.AdmissibleFor S k) (e : ι → κ) : (C.comap e).AdmissibleFor (S.comap e) k :=
  ⟨h.toAdmissible.comap e, h.honest.comap e⟩

/-- The tape port moves one word per call. -/
theorem tapeSpec_maxArity : tapeSpec.MaxArity 1 := fun _ => le_rfl

theorem OCost.unit_admissibleFor_tape : (OCost.unit : OCost TapeOp).AdmissibleFor tapeSpec 1 :=
  OCost.unit_admissible.admissibleFor tapeSpec_maxArity

theorem OCost.ofCost_admissibleFor {C : CostModel} (h : C.Admissible) :
    (OCost.ofCost C).AdmissibleFor tapeSpec 1 :=
  (OCost.ofCost_admissible h).admissibleFor tapeSpec_maxArity

/-- The syntactic running time, exact for `Straight` code and an upper bound for
`LoopFree` code (`Exec.straight_time_eq`, `Exec.time_le_staticTime_of_loopFree`). A call
costs its port's price. The same two hazards as `Caliper.Stmt.staticTime` (0 on `whileNZ`,
the base only on dynamic `memAlloc`) apply: quote `staticTime?` at the API surface. -/
def Stmt.staticTime (C : OCost ι) : Stmt ι w → ℕ
  | .skip => 0
  | .seq c₁ c₂ => c₁.staticTime C + c₂.staticTime C
  | .query o .. => C.query o
  | .imm .. => C.imm
  | .mov .. => C.mov
  | .un op .. => C.un op
  | .bin op .. => C.bin op
  | .memAlloc .. => C.memAlloc
  | .memAllocI _ n => C.memAlloc + n * C.allocPerWord
  | .memFree _ => C.memFree
  | .memLen .. => C.memLen
  | .memLoad .. => C.memLoad
  | .memStore .. => C.memStore
  | .memPush .. => C.memPush
  | .memPop _ => C.memPop
  | .ifNZ _ t e => C.branch + max (t.staticTime C) (e.staticTime C)
  | .whileNZ .. => 0

/-- The static running time as a partial function: `some n` exactly when the statement is
straight-line with static time `n` (`staticTime?_eq_some`). -/
def Stmt.staticTime? (C : OCost ι) : Stmt ι w → Option ℕ
  | .seq c₁ c₂ => (c₁.staticTime? C).bind fun t₁ => (c₂.staticTime? C).map (t₁ + ·)
  | .memAlloc .. => none
  | .ifNZ .. => none
  | .whileNZ .. => none
  | c => some (c.staticTime C)

/-- `staticTime?` characterised: `some n` precisely on straight-line code of static
time `n`. -/
theorem Stmt.staticTime?_eq_some {C : OCost ι} {c : Stmt ι w} {n : ℕ} :
    c.staticTime? C = some n ↔ c.Straight ∧ c.staticTime C = n := by
  induction c generalizing n with
  | seq c₁ c₂ ih₁ ih₂ =>
    constructor
    · intro h
      simp only [Stmt.staticTime?] at h
      cases h₁ : c₁.staticTime? C with
      | none => simp [h₁] at h
      | some t₁ =>
        cases h₂ : c₂.staticTime? C with
        | none => simp [h₁, h₂] at h
        | some t₂ =>
          simp only [h₁, h₂, Option.bind_some, Option.map_some, Option.some.injEq] at h
          obtain ⟨hs₁, ht₁⟩ := ih₁.mp h₁
          obtain ⟨hs₂, ht₂⟩ := ih₂.mp h₂
          exact ⟨⟨hs₁, hs₂⟩, by simp only [Stmt.staticTime]; omega⟩
    · rintro ⟨hs, rfl⟩
      simp only [Stmt.staticTime?, ih₁.mpr ⟨hs.1, rfl⟩, ih₂.mpr ⟨hs.2, rfl⟩,
        Option.bind_some, Option.map_some, Stmt.staticTime]
  | memAlloc | ifNZ | whileNZ =>
    simp only [Stmt.staticTime?]
    exact ⟨fun h => by simp at h, fun h => h.1.elim⟩
  | _ => simp [Stmt.staticTime?, Stmt.Straight]

/-- On straight-line code, `staticTime?` succeeds and agrees with `staticTime`. -/
theorem Stmt.Straight.staticTime?_eq {c : Stmt ι w} (hs : c.Straight) (C : OCost ι) :
    c.staticTime? C = some (c.staticTime C) :=
  Stmt.staticTime?_eq_some.mpr ⟨hs, rfl⟩

/-- Static time of a renamed program is the static time of the original under the
repriced table. -/
@[simp] theorem Stmt.staticTime_mapO (C : OCost κ) (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).staticTime C = c.staticTime (C.comap e) := by
  induction c <;> simp_all [Stmt.mapO, Stmt.staticTime, OCost.comap]

/-! ## Generic tape access -/

/-- A port type with a designated tape port, for generic library code that draws words
without being renamed (`Stmt.rand`). -/
class HasTape (ι : Type) where
  /-- The tape port. -/
  tape : ι

instance : HasTape TapeOp := ⟨.rand⟩

/-- The tape of the left summand (preferred when both summands have one). -/
instance (priority := 200) instHasTapeSumInl [HasTape ι] : HasTape (ι ⊕ κ) :=
  ⟨.inl HasTape.tape⟩

/-- The tape of the right summand, when the left has none. -/
instance (priority := 100) instHasTapeSumInr [HasTape κ] : HasTape (ι ⊕ κ) :=
  ⟨.inr HasTape.tape⟩

/-- The old `rand d` as a derived instruction: one call to the tape port, no arguments,
answer into `d`. -/
abbrev Stmt.rand [HasTape ι] (d : Reg) : Stmt ι w := .query HasTape.tape [d] []

/-- `rand` is well-formed for any interface giving the tape port arity `0 → 1`. -/
theorem Stmt.wellArity_rand [HasTape ι] (S : OSpec ι) (hd : S.dom HasTape.tape = 0)
    (hc : S.cod HasTape.tape = 1) (d : Reg) : (Stmt.rand (w := w) d : Stmt ι w).WellArity S := by
  simp [Stmt.WellArity, hd, hc]

example : (Stmt.rand 3 : Stmt TapeOp 8).WellArity tapeSpec := by decide
example : ((Stmt.rand 3 : Stmt TapeOp 8).mapO Sum.inl : Stmt (TapeOp ⊕ Empty) 8).WellArity
    (tapeSpec.sum OSpec.empty) := by decide
example : (Stmt.query TapeOp.rand [1, 1] [] : Stmt TapeOp 8).WellArity tapeSpec = False := by
  simp [Stmt.WellArity]
example : (Stmt.seq (.imm 1 5) (.bin .add 2 1 1) : Stmt TapeOp 8).QueryFree := by decide

end Caliper.Oracle
