import Mathlib.Tactic

/-!
# A unit-cost oracle machine

A small imperative language whose every instruction runs in constant time, intended
as a compilation target for languages that want certified resource bounds. Programs
carry machine-checked upper bounds on running time and memory. Design rationale, the
lowering contract and the trust boundary are in `docs/00-overview.md`, the oracle layer
in `docs/07-oracles.md` and `docs/design/oracles.md`; this module is the machine.

Buffers, not a RAM: the machine has an unbounded supply of independent, named
buffers, so the only separation fact a proof ever needs is `b₁ ≠ b₂` on buffer
names, decidable over `ℕ` (`bufs_setBuf_ne`). Names are part of the syntax, never
runtime values, so a program cannot alias two buffers; buffer *lengths* are fully
dynamic.

**Oracles.** The machine's only source of input is the call `query o dsts args`: it sends
the words in the registers `args` to the port `o : ι` of an interface `S : OSpec ι`, and
writes the answer words into `dsts`. Ports are syntax, like registers and buffer names. The
interface fixes each port's argument and answer arity, and a call whose register lists do
not match it has no derivation: it faults. What an oracle *does* is not part of the
machine: `Exec` is relational in the answers, recording them in a transcript. The random
tape is one port (`TapeOp`, `tapeSpec`, `Stmt.rand`); a fixed tape, a hash function or an
adversary are implementations of an interface. Every call costs exactly one time unit, and
oracles are computationally magic: whatever they compute and whatever state they keep is
free beyond that unit and outside the memory metric. The number of calls is bounded by the
running time (`Exec.length_le_time`).

Every constructor other than `seq`/`ifNZ`/`whileNZ` is one instruction priced by a
`CostModel`, a table indexed by the *instruction*, never by the state (a call is priced
`1`, independently of the table). That is the content of "unit time":
`straight_time_eq` says a branch-free program's running time is a syntactic constant,
whatever the oracles answer. Two consequences for the instruction set:

* Memory is reserved, not initialised: `memAlloc`/`memAllocI` reserve capacity
  without a `memset`, and `memLoad` requires `i < size`, so uninitialised capacity
  is never observable and initialisation is paid for by the pushes and stores that
  perform it. Acquisition is charged `C.memAlloc + n * C.allocPerWord`, at least a
  tick per word, so nothing acquires `n` words in `o(n)` time and peak memory is
  bounded by running time (`Exec.peak_le_time`).
* `memPush` requires free capacity (a proof obligation, like `memLoad`'s in-range
  obligation), hence is worst-case unit time: no doubling, no amortisation
  anywhere in the machine. A growable vector is a library on top.

`Exec S C c s τ s' t d p`: from `s`, `c` terminates in `s'` with oracle transcript `τ`,
spending `t` time units, with net live-memory change `d` (signed words) and peak growth `p`
above the starting level. For a fixed transcript the machine is deterministic
(`Exec.deterministic`); a program is a deterministic oracle strategy (`Exec.coherent`).
Live memory is the sum of reserved buffer capacities, so push and pop are memory-neutral,
and so is a call. Registers are outside the dynamic profile: their lifetimes are static, so
the register footprint is the inferred peak `Stmt.regPeak₀` (`Liveness.lean`). Profiles
compose as high-water marks:

    seq:  net = d₁ + d₂        peak = max p₁ (d₁ + p₂)

so a scratch buffer reused across `n` iterations is charged once, not `n` times
(`ScratchLoop` in `Examples.lean`). Always `0 ≤ p` and `d ≤ p` (`peak_nonneg`,
`net_le_peak`); allocation-free code has `d ≤ 0 ∧ p ≤ 0` (`allocFree_space`). Time
is `ℕ`, the memory indices `ℤ`, so `omega` closes the arithmetic. Out-of-range
accesses have no `Exec` derivation, so exhibiting one proves memory safety along
the way.

The reference interpreter `run` (end of the module) executes a program against a
deterministic implementation `DImpl`, and agrees with `Exec` (`run_sound`, `run_complete`).
-/

namespace Caliper

/-- Registers are unbounded in number; the builder allocates them, so a program uses
finitely many and a real compiler would give each one a stack slot. -/
abbrev Reg := ℕ

/-- Buffer names. Static: part of the syntax, never a runtime value. -/
abbrev BufId := ℕ

/-- Machine words. Fixed at `w = 64` by the `Caliper64` surface. -/
abbrev Word (w : ℕ) := BitVec w

variable {ι κ μ : Type} {w : ℕ}

/-! ## Operations -/

inductive UnOp where
  | not | neg | isZero | isNonZero
deriving DecidableEq, Repr, Inhabited

inductive BinOp where
  | add | sub | mul
  /-- High word of the widening unsigned multiply (`MULHU` on RISC-V M, `UMULH` on
  AArch64, the `RDX` half of `MUL` on x86-64). With `mul` it gives the full `2w`-bit
  product, the primitive field reduction (Goldilocks, Montgomery) needs. -/
  | mulhi
  | udiv | umod
  | and | or | xor | shl | shr
  | eq | ne | ult | ule
deriving DecidableEq, Repr, Inhabited

@[simp] def UnOp.eval : UnOp → Word w → Word w
  | .not, x => ~~~x
  | .neg, x => -x
  | .isZero, x => if x = 0 then 1 else 0
  | .isNonZero, x => if x = 0 then 0 else 1

/-- Shifts by an amount `≥ w` produce `0` (`BitVec` semantics). A backend targeting
x86/ARM, where the shift amount is masked, must emit an explicit mask. -/
@[simp] def BinOp.eval : BinOp → Word w → Word w → Word w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .mulhi, x, y => BitVec.ofNat w (x.toNat * y.toNat / 2 ^ w)
  | .udiv, x, y => x / y
  | .umod, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< y.toNat
  | .shr, x, y => x >>> y.toNat
  | .eq, x, y => if x = y then 1 else 0
  | .ne, x, y => if x = y then 0 else 1
  | .ult, x, y => if x.toNat < y.toNat then 1 else 0
  | .ule, x, y => if x.toNat ≤ y.toNat then 1 else 0

/-! ## Oracle interfaces -/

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

/-! ## Syntax -/

/-- Statements over the oracle ports `ι`. The whole language, and the whole surface the
cost model has to be trusted about. Structures, typed values, arrays-of-structs and
subroutines are built on top at *generation* time (`Builder.lean`) and compile to these
instructions. Deterministic code is written generically in `ι`, so it runs unchanged in
every oracle world. -/
inductive Stmt (ι : Type) (w : ℕ) where
  /-- No-op. -/
  | skip
  /-- Sequencing, written `c₁ ;; c₂`. -/
  | seq (c₁ c₂ : Stmt ι w)
  /-- `d ← v` -/
  | imm (d : Reg) (v : Word w)
  /-- `dsts ← o(args)`: one oracle call. Sends the words in the registers `args` to port
  `o` and writes the answer words into `dsts`. Costs exactly one time unit whatever the
  table (oracles are computationally magic), and is memory-neutral (oracle state is
  outside the memory metric). A call whose register lists do not match the interface, or
  whose `dsts` repeat a register, has no derivation (`Exec.query`): it faults. The old
  `rand d` is `Stmt.rand d`, one call to a tape port. -/
  | query (o : ι) (dsts args : List Reg)
  /-- `d ← a` -/
  | mov (d a : Reg)
  /-- `d ← op a` -/
  | un (op : UnOp) (d a : Reg)
  /-- `d ← a op b` -/
  | bin (op : BinOp) (d a b : Reg)
  /-- `b ← alloc(regs n)`: reserve capacity for that many words, empty fill, freeing
  whatever `b` held. Reserved words are charged but uninitialised, unreadable until
  pushed. Time is `C.memAlloc + cap * C.allocPerWord` with `cap` the *runtime*
  register value, so the time is data-dependent: excluded from `Stmt.Straight`, and
  `staticTime?` returns `none`. Use `memAllocI` for a generation-time capacity. -/
  | memAlloc (b : BufId) (n : Reg)
  /-- `b ← alloc(n)` with the capacity `n` an immediate in the syntax: same semantics
  as `memAlloc` at that capacity, but the charge `C.memAlloc + n * C.allocPerWord` is
  a pure function of the instruction, so static pricing (`Stmt.Straight`,
  `staticTime`) applies.

  Hazard: the immediate is a bare `ℕ`, so unlike `memAlloc`, whose capacity comes
  from a `w`-bit register and is `< 2 ^ w`, a `memAllocI` with `n ≥ 2 ^ w` is
  expressible. Every cost and semantics theorem still holds, but a buffer filled past
  `2 ^ w` words makes `memLen` read back a wrapped length. Keep immediate capacities
  `< 2 ^ w`; the builder's `Mem.allocI` enforces that bound. -/
  | memAllocI (b : BufId) (n : ℕ)
  /-- `free b`: release `b`'s capacity entirely. Releasing is always free
  (`C.memFree = 0` in both shipped tables): the buffer's whole lifetime was paid at
  acquisition, whose charge prices creation and destruction (see `CostModel.memFree`).
  A `memFree` of a never-acquired buffer is statically detectable, since buffer names
  are syntax, so a backend can elide it like `free(NULL)`. -/
  | memFree (b : BufId)
  /-- `d ← |b|` (the filled length, not the capacity). The length is loaded as
  `BitVec.ofNat w size`, so it is exact only while the size is `< 2 ^ w`; past that
  it reads back wrapped, reachable only through a `memAllocI` immediate capacity
  `≥ 2 ^ w`, since register-driven capacities are `< 2 ^ w`. -/
  | memLen (d : Reg) (b : BufId)
  /-- `d ← b[i]`; requires `i < |b|`. -/
  | memLoad (d : Reg) (b : BufId) (i : Reg)
  /-- `b[i] ← src`; requires `i < |b|`. -/
  | memStore (b : BufId) (i src : Reg)
  /-- `b.push src`; requires free capacity (`|b| < cap b`), hence worst-case unit
  time. Memory-neutral: the word was charged at `memAlloc`. -/
  | memPush (b : BufId) (src : Reg)
  /-- `b.pop`; a no-op on an empty buffer. Keeps the capacity, so memory-neutral. -/
  | memPop (b : BufId)
  | ifNZ (c : Reg) (thn els : Stmt ι w)
  /-- `guard; while (c ≠ 0) { body; guard }`. The guard is a *statement* because
  computing a loop condition costs real instructions; as an expression it would
  smuggle in unaccounted work. `c` is the register the guard leaves its verdict in. -/
  | whileNZ (guard : Stmt ι w) (c : Reg) (body : Stmt ι w)
deriving Repr, Inhabited, BEq, DecidableEq

@[inherit_doc] infixr:60 " ;; " => Stmt.seq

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
    (a ;; b).mapO e = (a.mapO e ;; b.mapO e) := rfl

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
Decidable for decidable `p`. -/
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

/-- No call sites at all: deterministic code. Its runs have the empty transcript
(`Exec.transcript_nil_of_queryFree`), whatever the interface. -/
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

/-- Every program over the empty port type is query-free. -/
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
@[simp] theorem Stmt.toEmpty_empty (c : Stmt Empty w) (h : c.QueryFree) :
    c.toEmpty h = c := by
  have := Stmt.mapO_toEmpty h
  rwa [show (Empty.elim : Empty → Empty) = id from funext fun o => o.elim,
    Stmt.mapO_id] at this

/-! ## Arity discipline -/

/-- `c.WellArity S`: every call site of `c` (reached or not) matches the interface: as
many argument registers as `S.dom o`, as many destination registers as `S.cod o`, and no
destination repeated. Decidable, so `decide` checks it on concrete code. A call violating
it has no `Exec` derivation (`Exec.not_query_of_not_wellArity`); this is the static check
that rules such faults out. -/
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

/-! ## The tape port -/

/-- The single port of the random-tape interface. -/
inductive TapeOp where
  /-- Draw one word. -/
  | rand
deriving DecidableEq, Repr, Inhabited

/-- The tape interface: `rand` takes no argument and answers one word. -/
def tapeSpec : OSpec TapeOp := ⟨fun _ => 0, fun _ => 1⟩

@[simp] theorem tapeSpec_dom (o : TapeOp) : tapeSpec.dom o = 0 := rfl
@[simp] theorem tapeSpec_cod (o : TapeOp) : tapeSpec.cod o = 1 := rfl

/-- The tape port moves one word per call. -/
theorem tapeSpec_maxArity : tapeSpec.MaxArity 1 := fun _ => le_rfl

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
    (hc : S.cod HasTape.tape = 1) (d : Reg) :
    (Stmt.rand (w := w) d : Stmt ι w).WellArity S := by
  simp [Stmt.WellArity, hd, hc]

/-! ## Cost model

Per-instruction costs. Every field is a function of the *instruction* only; nothing
here can look at the machine state, which is why running time is data-independent.
The default is the uniform model (everything 1); `cycles` below is a rough
Skylake-ish latency table, and any bound proved generically over `C` instantiates to
both. An oracle call has no entry: it costs exactly one unit in every table. -/
structure CostModel where
  imm : ℕ := 1
  mov : ℕ := 1
  un : UnOp → ℕ := fun _ => 1
  bin : BinOp → ℕ := fun _ => 1
  /-- Base cost of a reservation, on top of the per-word charge: an allocation costs
  `memAlloc + capacity * allocPerWord`. 0 in both shipped tables, since static buffer
  names and explicit capacities admit an arena/bump allocator, so creation is a
  pointer bump amortized into the per-word charge. `CostModel.Admissible` exempts
  this base; `allocPerWord` keeps the per-word charge ≥ 1. -/
  memAlloc : ℕ := 0
  /-- Per-word cost of acquiring capacity. Any model with `1 ≤ allocPerWord`
  makes peak memory bounded by running time (`Exec.peak_le_time`): no program can
  hold more live words than it has spent time steps. -/
  allocPerWord : ℕ := 1
  /-- Cost of releasing a buffer's capacity: 0 in both shipped tables. Every
  `memFree` pairs with a unique earlier acquisition of the same buffer, whose charge
  prices creation and destruction; a freelist push, deferred coalescing or an
  `munmap` teardown are each bounded by the size-linear work already paid there. A
  `memFree` with no matching acquisition is statically detectable and elidable, like
  `free(NULL)`. `CostModel.Admissible` exempts it. -/
  memFree : ℕ := 0
  memLen : ℕ := 1
  memLoad : ℕ := 1
  memStore : ℕ := 1
  memPush : ℕ := 1
  memPop : ℕ := 1
  /-- Cost of testing a condition register and taking the branch. -/
  branch : ℕ := 1

/-- Uniform model: every priced entry is 1, so acquiring capacity costs one tick per
word with no base, and releasing is free (see `memAlloc`, `memFree`). -/
def CostModel.unit : CostModel := {}

/-- A coarse "cycles on a modern out-of-order core" model, here to show that bounds
proved generically over `C` are not tied to the uniform model. -/
def CostModel.cycles : CostModel where
  bin := fun op => match op with
    | .mul | .mulhi => 3
    | .udiv | .umod => 30
    | _ => 1
  memAlloc := 0   -- no malloc: static buffer names admit an arena/bump allocator
  -- one cycle per acquired word: a cache-line-amortised first touch. Kept ≥ 1 so
  -- `Exec.peak_le_time` applies to this table.
  allocPerWord := 1
  memFree := 0    -- release is free; priced per word at acquisition
  memLoad := 4     -- L1 hit
  memStore := 4
  memPush := 5
  branch := 2     -- mispredict-amortised

/-- Every table entry pricing an instruction is at least one time unit: no
instruction runs for free, and no word of live memory is acquired for free. (An oracle
call costs exactly one unit in every table, so it needs no entry here.)

The predicate exists because every cost theorem is generic in `C`, and a degenerate
table with a zero entry makes cost claims vacuous: a model pricing real work at zero
certifies any program under any budget, and peak memory can exceed running time.
Under an admissible model every executed non-release instruction contributes a tick
to `t`, and the `allocPerWord` field is literally the `1 ≤ C.allocPerWord`
hypothesis of `Exec.peak_le_time`. Both shipped tables are proved admissible
(`CostModel.unit.admissible`, `CostModel.cycles.admissible`).

Two exemptions, both free-is-free: the release `memFree`, whose work was priced into
the acquisition that created the buffer, and the alloc *base* `memAlloc`, since
`allocPerWord` already keeps the full acquisition charge ≥ 1 per word. The only
zero-time allocation is the zero-capacity one, which acquires nothing. -/
structure CostModel.Admissible (C : CostModel) : Prop where
  imm : 1 ≤ C.imm
  mov : 1 ≤ C.mov
  un : ∀ op, 1 ≤ C.un op
  bin : ∀ op, 1 ≤ C.bin op
  allocPerWord : 1 ≤ C.allocPerWord
  memLen : 1 ≤ C.memLen
  memLoad : 1 ≤ C.memLoad
  memStore : 1 ≤ C.memStore
  memPush : 1 ≤ C.memPush
  memPop : 1 ≤ C.memPop
  branch : 1 ≤ C.branch

/-- The uniform table is admissible: every priced entry is literally 1. -/
theorem CostModel.unit.admissible : CostModel.unit.Admissible := by
  constructor <;> first
    | decide
    | exact fun op => by cases op <;> decide

/-- The calibrated cycles table is admissible: every priced entry is ≥ 1. -/
theorem CostModel.cycles.admissible : CostModel.cycles.Admissible := by
  constructor <;> first
    | decide
    | exact fun op => by cases op <;> decide

/-! ## Machine state -/

/-- Registers hold words; buffers hold arrays of words (the filled prefix) plus a
reserved capacity. All indexed by `ℕ` and represented as functions, which makes the
separation lemmas below one-liners. Buffers are real `Array`s so that the interpreter
does not walk a closure chain per element. There is no input cursor: the state of an
oracle (a tape position, a random-oracle table) is hidden state of its implementation. -/
structure State (w : ℕ) where
  regs : Reg → Word w
  bufs : BufId → Array (Word w)
  /-- Reserved capacity in words; live memory is the sum of capacities. -/
  caps : BufId → ℕ

/-- The initial state: all registers zero, all buffers empty and unallocated. -/
def State.init (w : ℕ) : State w where
  regs _ := 0
  bufs _ := #[]
  caps _ := 0

def State.setReg (s : State w) (d : Reg) (v : Word w) : State w :=
  { s with regs := fun r => if r = d then v else s.regs r }

/-- Write answer words into destination registers, left to right, stopping at the shorter
list. `Exec.query` only ever uses it with `dsts.Nodup` and equal lengths, where it is
unambiguous (`regs_setRegs_of_nodup`). -/
def State.setRegs : State w → List Reg → List (Word w) → State w
  | s, d :: ds, v :: vs => (s.setReg d v).setRegs ds vs
  | s, _, _ => s

/-- Update the filled contents of `b` (capacity unchanged). -/
def State.setBuf (s : State w) (b : BufId) (a : Array (Word w)) : State w :=
  { s with bufs := fun b' => if b' = b then a else s.bufs b' }

/-- Reserve capacity `n` for `b`, dropping its old contents and capacity.
`allocBuf b 0` is `memFree`'s effect. -/
def State.allocBuf (s : State w) (b : BufId) (n : ℕ) : State w :=
  { s with bufs := fun b' => if b' = b then #[] else s.bufs b',
           caps := fun b' => if b' = b then n else s.caps b' }

@[simp] theorem regs_setReg_self (s : State w) (d : Reg) (v : Word w) :
    (s.setReg d v).regs d = v := by simp [State.setReg]

@[simp] theorem regs_setReg_ne (s : State w) {d r : Reg} (v : Word w) (h : r ≠ d) :
    (s.setReg d v).regs r = s.regs r := by simp [State.setReg, h]

@[simp] theorem bufs_setReg (s : State w) (d : Reg) (v : Word w) :
    (s.setReg d v).bufs = s.bufs := rfl

@[simp] theorem bufs_setBuf_self (s : State w) (b : BufId) (a : Array (Word w)) :
    (s.setBuf b a).bufs b = a := by simp [State.setBuf]

/-- The separation theory, in full: writing buffer `b` leaves buffer `b'` alone, with
a side condition decidable over two `ℕ`s. -/
@[simp] theorem bufs_setBuf_ne (s : State w) {b b' : BufId} (a : Array (Word w))
    (h : b' ≠ b) : (s.setBuf b a).bufs b' = s.bufs b' := by simp [State.setBuf, h]

@[simp] theorem regs_setBuf (s : State w) (b : BufId) (a : Array (Word w)) :
    (s.setBuf b a).regs = s.regs := rfl

@[simp] theorem caps_setBuf (s : State w) (b : BufId) (a : Array (Word w)) :
    (s.setBuf b a).caps = s.caps := rfl

@[simp] theorem caps_setReg (s : State w) (d : Reg) (v : Word w) :
    (s.setReg d v).caps = s.caps := rfl

@[simp] theorem regs_allocBuf (s : State w) (b : BufId) (n : ℕ) :
    (s.allocBuf b n).regs = s.regs := rfl

@[simp] theorem bufs_allocBuf_self (s : State w) (b : BufId) (n : ℕ) :
    (s.allocBuf b n).bufs b = #[] := by simp [State.allocBuf]

@[simp] theorem bufs_allocBuf_ne (s : State w) {b b' : BufId} (n : ℕ)
    (h : b' ≠ b) : (s.allocBuf b n).bufs b' = s.bufs b' := by simp [State.allocBuf, h]

@[simp] theorem caps_allocBuf_self (s : State w) (b : BufId) (n : ℕ) :
    (s.allocBuf b n).caps b = n := by simp [State.allocBuf]

@[simp] theorem caps_allocBuf_ne (s : State w) {b b' : BufId} (n : ℕ)
    (h : b' ≠ b) : (s.allocBuf b n).caps b' = s.caps b' := by simp [State.allocBuf, h]

@[simp] theorem setRegs_nil_left (s : State w) (vs : List (Word w)) : s.setRegs [] vs = s := by
  cases vs <;> rfl

@[simp] theorem setRegs_nil_right (s : State w) (ds : List Reg) : s.setRegs ds [] = s := by
  cases ds <;> rfl

@[simp] theorem setRegs_cons (s : State w) (d : Reg) (ds : List Reg) (v : Word w)
    (vs : List (Word w)) : s.setRegs (d :: ds) (v :: vs) = (s.setReg d v).setRegs ds vs := rfl

@[simp] theorem bufs_setRegs (s : State w) (ds : List Reg) (vs : List (Word w)) :
    (s.setRegs ds vs).bufs = s.bufs := by
  induction ds generalizing s vs with
  | nil => simp
  | cons d ds ih => cases vs <;> simp [ih]

@[simp] theorem caps_setRegs (s : State w) (ds : List Reg) (vs : List (Word w)) :
    (s.setRegs ds vs).caps = s.caps := by
  induction ds generalizing s vs with
  | nil => simp
  | cons d ds ih => cases vs <;> simp [ih]

/-- A register outside the destinations keeps its value. -/
theorem regs_setRegs_of_not_mem (s : State w) {ds : List Reg} (vs : List (Word w)) {r : Reg}
    (h : r ∉ ds) : (s.setRegs ds vs).regs r = s.regs r := by
  induction ds generalizing s vs with
  | nil => simp
  | cons d ds ih =>
    simp only [List.mem_cons, not_or] at h
    cases vs with
    | nil => simp
    | cons v vs => rw [setRegs_cons, ih _ _ h.2, regs_setReg_ne _ _ h.1]

/-- With distinct destinations, the `i`-th destination receives the `i`-th answer word. -/
theorem regs_setRegs_of_nodup (s : State w) {ds : List Reg} {vs : List (Word w)}
    (hn : ds.Nodup) (hl : ds.length = vs.length) (i : ℕ) (hi : i < ds.length) :
    (s.setRegs ds vs).regs ds[i] = vs[i]'(hl ▸ hi) := by
  induction ds generalizing s vs i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.nodup_cons] at hn
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [setRegs_cons]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [regs_setRegs_of_not_mem _ _ hn.1, regs_setReg_self]
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact ih _ hn.2 hl i (by simpa using hi)

/-- A one-word call writes its answer like `setReg`. -/
@[simp] theorem setRegs_singleton (s : State w) (d : Reg) (v : Word w) :
    s.setRegs [d] [v] = s.setReg d v := rfl

/-! ## Transcripts -/

/-- One oracle interaction: the port, the words sent, the words received. -/
structure Query (ι : Type) (w : ℕ) where
  o : ι
  arg : List (Word w)
  ans : List (Word w)
deriving DecidableEq, Repr

/-- The oracle interactions of a run, in order. -/
abbrev Transcript (ι : Type) (w : ℕ) := List (Query ι w)

/-- Rename the port of an interaction. -/
def Query.map (e : ι → κ) (q : Query ι w) : Query κ w := ⟨e q.o, q.arg, q.ans⟩

@[simp] theorem Query.map_o (e : ι → κ) (q : Query ι w) : (q.map e).o = e q.o := rfl
@[simp] theorem Query.map_arg (e : ι → κ) (q : Query ι w) : (q.map e).arg = q.arg := rfl
@[simp] theorem Query.map_ans (e : ι → κ) (q : Query ι w) : (q.map e).ans = q.ans := rfl

theorem Query.map_injective {e : ι → κ} (he : Function.Injective e) :
    Function.Injective (Query.map (w := w) e) := by
  rintro ⟨o, x, a⟩ ⟨o', x', a'⟩ h
  simp only [Query.map, Query.mk.injEq] at h
  obtain ⟨h1, rfl, rfl⟩ := h
  rw [he h1]

/-- The result of a terminating run: final state, time, net and peak memory. -/
abbrev Outcome (w : ℕ) := State w × ℕ × ℤ × ℤ

/-! ## Semantics

`Exec S C c s τ s' t d p`: statement `c` takes state `s` to `s'` against the interface `S`,
with oracle transcript `τ`, spending `t` time units, changing live memory by `d` words
(net, signed) with peak growth `p`.

Out-of-range `memLoad`/`memStore`, a `memPush` without capacity, and an ill-shaped call
have no rule, so a derivation witnesses memory safety and arity discipline. -/
inductive Exec (S : OSpec ι) (C : CostModel) :
    Stmt ι w → State w → Transcript ι w → State w → ℕ → ℤ → ℤ → Prop where
  | skip {s} : Exec S C .skip s [] s 0 0 0
  | seq {c₁ c₂ s s₁ s₂ τ₁ τ₂ t₁ d₁ p₁ t₂ d₂ p₂} :
      Exec S C c₁ s τ₁ s₁ t₁ d₁ p₁ → Exec S C c₂ s₁ τ₂ s₂ t₂ d₂ p₂ →
      Exec S C (c₁ ;; c₂) s (τ₁ ++ τ₂) s₂ (t₁ + t₂) (d₁ + d₂) (max p₁ (d₁ + p₂))
  | imm {d v s} : Exec S C (.imm d v) s [] (s.setReg d v) C.imm 0 0
  /-- One call, at price `1`. The answer `ans` is arbitrary except for its length: the
  judgment ranges over every answer, an implementation decides which occur. The four
  premises are the arity discipline; without them a call has no derivation. -/
  | query {o dsts args s ans}
      (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
      (hans : ans.length = S.cod o) :
      Exec S C (.query o dsts args) s [⟨o, args.map s.regs, ans⟩] (s.setRegs dsts ans) 1 0 0
  | mov {d a s} : Exec S C (.mov d a) s [] (s.setReg d (s.regs a)) C.mov 0 0
  | un {op d a s} :
      Exec S C (.un op d a) s [] (s.setReg d (op.eval (s.regs a))) (C.un op) 0 0
  | bin {op d a b s} :
      Exec S C (.bin op d a b) s [] (s.setReg d (op.eval (s.regs a) (s.regs b)))
        (C.bin op) 0 0
  /-- Reserve capacity (dynamic, from a register): charges the new capacity, credits
  the old. Time is `C.memAlloc + cap * C.allocPerWord`, state-dependent, since the
  capacity is read from a register at runtime. -/
  | memAlloc {b n s} :
      Exec S C (.memAlloc b n) s [] (s.allocBuf b (s.regs n).toNat)
        (C.memAlloc + (s.regs n).toNat * C.allocPerWord)
        (((s.regs n).toNat : ℤ) - (s.caps b : ℤ))
        (max (((s.regs n).toNat : ℤ) - (s.caps b : ℤ)) 0)
  /-- Reserve capacity (immediate): identical semantics at capacity `n`, with the
  per-word time charge a pure function of the instruction. -/
  | memAllocI {b n s} :
      Exec S C (.memAllocI b n) s [] (s.allocBuf b n)
        (C.memAlloc + n * C.allocPerWord)
        ((n : ℤ) - (s.caps b : ℤ))
        (max ((n : ℤ) - (s.caps b : ℤ)) 0)
  /-- Free: credits the whole capacity, at time `C.memFree`, 0 in both shipped
  tables (release was priced at acquisition). -/
  | memFree {b s} :
      Exec S C (.memFree b) s [] (s.allocBuf b 0) C.memFree (-(s.caps b : ℤ)) 0
  | memLen {d b s} :
      Exec S C (.memLen d b) s [] (s.setReg d (BitVec.ofNat w (s.bufs b).size)) C.memLen 0 0
  | memLoad {d b i s} (h : (s.regs i).toNat < (s.bufs b).size) :
      Exec S C (.memLoad d b i) s [] (s.setReg d (s.bufs b)[(s.regs i).toNat]) C.memLoad 0 0
  | memStore {b i src s} (h : (s.regs i).toNat < (s.bufs b).size) :
      Exec S C (.memStore b i src) s []
        (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) h)) C.memStore 0 0
  /-- Push requires free capacity: no rule otherwise, so a derivation proves the
  program stays within what it reserved. Memory-neutral. -/
  | memPush {b src s} (h : (s.bufs b).size < s.caps b) :
      Exec S C (.memPush b src) s [] (s.setBuf b ((s.bufs b).push (s.regs src)))
        C.memPush 0 0
  /-- Pop keeps the capacity: memory-neutral. -/
  | memPop {b s} :
      Exec S C (.memPop b) s [] (s.setBuf b (s.bufs b).pop) C.memPop 0 0
  | ifNZ_true {c thn els s τ s' t d p} (h : s.regs c ≠ 0) :
      Exec S C thn s τ s' t d p → Exec S C (.ifNZ c thn els) s τ s' (C.branch + t) d p
  | ifNZ_false {c thn els s τ s' t d p} (h : s.regs c = 0) :
      Exec S C els s τ s' t d p → Exec S C (.ifNZ c thn els) s τ s' (C.branch + t) d p
  | while_done {g c b s s₁ τg tg dg pg} :
      Exec S C g s τg s₁ tg dg pg → s₁.regs c = 0 →
      Exec S C (.whileNZ g c b) s τg s₁ (tg + C.branch) dg pg
  | while_step {g c b s s₁ s₂ s₃ τg τb τl tg dg pg tb db pb tl dl pl} :
      Exec S C g s τg s₁ tg dg pg → s₁.regs c ≠ 0 → Exec S C b s₁ τb s₂ tb db pb →
      Exec S C (.whileNZ g c b) s₂ τl s₃ tl dl pl →
      Exec S C (.whileNZ g c b) s (τg ++ τb ++ τl) s₃ (tg + C.branch + tb + tl)
        (dg + db + dl) (max pg (dg + max pb (db + pl)))

variable {S : OSpec ι} {C : CostModel}

/-! ## Basic metatheory -/

/-- **Prefix uniqueness.** Two terminating runs from the same start whose transcripts are
compatible up to some continuation are the same run. Taking `ρ₁ = ρ₂ = []` gives
determinism given the transcript (`Exec.deterministic`); in general it is the unique
decomposition of a sequential transcript. -/
theorem Exec.prefix_unique {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂)
    {ρ₁ ρ₂ : Transcript ι w} (hρ : τ₁ ++ ρ₁ = τ₂ ++ ρ₂) :
    τ₁ = τ₂ ∧ s₁ = s₂ ∧ t₁ = t₂ ∧ d₁ = d₂ ∧ p₁ = p₂ := by
  induction h₁ generalizing τ₂ s₂ t₂ d₂ p₂ ρ₁ ρ₂ with
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih₁ h₁' hρ
      have hρ' := List.append_cancel_left hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih₂ h₂' hρ'
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | query =>
    cases h₂ with
    | query =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Query.mk.injEq] at hρ
      obtain ⟨⟨-, -, rfl⟩, -⟩ := hρ
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ifNZ_true h _ ih =>
    cases h₂ with
    | ifNZ_true _ h' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h' hρ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | ifNZ_false h' _ => exact absurd h' h
  | ifNZ_false h _ ih =>
    cases h₂ with
    | ifNZ_true h' _ => exact absurd h h'
    | ifNZ_false _ h' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h' hρ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | while_done _ hz ihg =>
    cases h₂ with
    | while_done hg' _ =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihg hg' hρ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | while_step hg' hnz' _ _ =>
      simp only [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := ihg hg' hρ; exact absurd hz hnz'
  | while_step _ hnz _ _ ihg ihb ihl =>
    cases h₂ with
    | while_done hg' hz' =>
      simp only [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := ihg hg' hρ; exact absurd hz' hnz
    | while_step hg' _ hb' hl' =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihg hg' hρ
      have hρ₁ := List.append_cancel_left hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihb hb' hρ₁
      have hρ₂ := List.append_cancel_left hρ₁
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihl hl' hρ₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases h₂; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Given the transcript the machine is deterministic: a statement has at most one
outcome per transcript, hence at most one cost, so "the" running time of a run is well
defined and a bound proved for one execution bounds all executions with the same oracle
answers. For query-free code the transcript is always `[]`, so the machine is
deterministic outright. -/
theorem Exec.deterministic {c : Stmt ι w} {s s₁ s₂ : State w} {τ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ s₂ t₂ d₂ p₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ d₁ = d₂ ∧ p₁ = p₂ :=
  (h₁.prefix_unique h₂ (ρ₁ := []) (ρ₂ := []) rfl).2

/-! ### Coherence: a program is a deterministic oracle strategy -/

/-- After any common prefix, two runs have either both stopped (with equal outcomes) or
both continue by asking the *same* question (answers may differ). -/
def Coh {X : Type} (τ₁ : Transcript ι w) (x₁ : X) (τ₂ : Transcript ι w) (x₂ : X) : Prop :=
  ∀ pre ρ₁ ρ₂, τ₁ = pre ++ ρ₁ → τ₂ = pre ++ ρ₂ →
    (ρ₁ = [] ∧ ρ₂ = [] ∧ x₁ = x₂) ∨
    (∃ q₁ q₂ ρ₁' ρ₂', ρ₁ = q₁ :: ρ₁' ∧ ρ₂ = q₂ :: ρ₂' ∧ q₁.o = q₂.o ∧ q₁.arg = q₂.arg)

theorem Coh.mono {X Y : Type} {τ₁ τ₂ : Transcript ι w} {x₁ x₂ : X} {y₁ y₂ : Y}
    (h : Coh τ₁ x₁ τ₂ x₂) (hxy : x₁ = x₂ → y₁ = y₂) : Coh τ₁ y₁ τ₂ y₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  rcases h pre ρ₁ ρ₂ e₁ e₂ with ⟨h1, h2, h3⟩ | h
  · exact Or.inl ⟨h1, h2, hxy h3⟩
  · exact Or.inr h

theorem Coh_nil {X : Type} {x₁ x₂ : X} (h : x₁ = x₂) :
    Coh (ι := ι) (w := w) [] x₁ [] x₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp e₁.symm
  obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp e₂.symm
  exact Or.inl ⟨rfl, rfl, h⟩

theorem Coh_single {X : Type} {q₁ q₂ : Query ι w} {x₁ x₂ : X} (ho : q₁.o = q₂.o)
    (ha : q₁.arg = q₂.arg) (h : q₁ = q₂ → x₁ = x₂) : Coh [q₁] x₁ [q₂] x₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  rcases List.append_eq_singleton_iff.mp e₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [List.nil_append] at e₂
    subst e₂
    exact Or.inr ⟨q₁, q₂, [], [], rfl, rfl, ho, ha⟩
  · rcases List.append_eq_singleton_iff.mp e₂.symm with ⟨h1, -⟩ | ⟨h1, rfl⟩
    · cases h1
    · simp only [List.cons.injEq, and_true] at h1
      exact Or.inl ⟨rfl, rfl, h h1⟩

theorem Coh_cons {X : Type} {q : Query ι w} {τ₁ τ₂ : Transcript ι w} {x₁ x₂ : X}
    (h : Coh (q :: τ₁) x₁ (q :: τ₂) x₂) : Coh τ₁ x₁ τ₂ x₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  exact h (q :: pre) ρ₁ ρ₂ (by rw [e₁]; rfl) (by rw [e₂]; rfl)

/-- Coherence composes along concatenation: the second halves only need to be coherent
when the first halves ended in the same place. -/
theorem Coh_append {X Z : Type} {α₁ α₂ β₁ β₂ : Transcript ι w} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hα : Coh α₁ x₁ α₂ x₂) (hβ : x₁ = x₂ → Coh β₁ z₁ β₂ z₂) :
    Coh (α₁ ++ β₁) z₁ (α₂ ++ β₂) z₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  rcases List.append_eq_append_iff.mp e₁.symm with ⟨as₁, hα₁, hρ₁⟩ | ⟨bs₁, hp₁, hβ₁⟩ <;>
  rcases List.append_eq_append_iff.mp e₂.symm with ⟨as₂, hα₂, hρ₂⟩ | ⟨bs₂, hp₂, hβ₂⟩
  · -- the split point lies inside both first halves
    rcases hα pre as₁ as₂ hα₁ hα₂ with ⟨rfl, rfl, hx⟩ | ⟨q₁, q₂, r₁, r₂, rfl, rfl, ho, ha⟩
    · simp only [List.nil_append] at hρ₁ hρ₂
      subst hρ₁ hρ₂
      exact hβ hx [] _ _ rfl rfl
    · exact Or.inr ⟨q₁, q₂, r₁ ++ β₁, r₂ ++ β₂, hρ₁, hρ₂, ho, ha⟩
  · rcases hα α₂ (bs₂ ++ as₁) [] (by rw [hα₁, hp₂, List.append_assoc]) (by simp) with
      ⟨h0, -, hx⟩ | ⟨_, _, _, _, -, h0, -⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0
      simp only [List.nil_append] at hρ₁ hβ₂
      subst hρ₁ hβ₂
      exact hβ hx [] _ _ rfl rfl
    · cases h0
  · rcases hα α₁ [] (bs₁ ++ as₂) (by simp) (by rw [hα₂, hp₁, List.append_assoc]) with
      ⟨-, h0, hx⟩ | ⟨_, _, _, _, h0, -, -⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0
      simp only [List.nil_append] at hρ₂ hβ₁
      subst hρ₂ hβ₁
      exact hβ hx [] _ _ rfl rfl
    · cases h0
  · rw [hp₁] at hp₂
    rcases List.append_eq_append_iff.mp hp₂ with ⟨cs, hc, hb⟩ | ⟨cs, hc, hb⟩
    · rcases hα α₁ [] cs (by simp) hc with ⟨-, rfl, hx⟩ | ⟨_, _, _, _, h0, -, -⟩
      · simp only [List.append_nil, List.nil_append] at hc hb
        subst hb
        exact hβ hx bs₁ ρ₁ ρ₂ hβ₁ hβ₂
      · cases h0
    · rcases hα α₂ cs [] hc (by simp) with ⟨rfl, -, hx⟩ | ⟨_, _, _, _, -, h0, -⟩
      · simp only [List.append_nil, List.nil_append] at hc hb
        subst hb
        exact hβ hx bs₂ ρ₁ ρ₂ hβ₁ hβ₂
      · cases h0

theorem Coh_stop_left {X Z : Type} {α₁ α₂ β₂ : Transcript ι w} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hα : Coh α₁ x₁ α₂ x₂) (hne : x₁ = x₂ → False) : Coh α₁ z₁ (α₂ ++ β₂) z₂ := by
  have h := Coh_append (β₁ := []) (β₂ := β₂) (z₁ := z₁) (z₂ := z₂) hα
    (fun hx => (hne hx).elim)
  simpa using h

theorem Coh_stop_right {X Z : Type} {α₁ α₂ β₁ : Transcript ι w} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hα : Coh α₁ x₁ α₂ x₂) (hne : x₁ = x₂ → False) : Coh (α₁ ++ β₁) z₁ α₂ z₂ := by
  have h := Coh_append (β₁ := β₁) (β₂ := []) (z₁ := z₁) (z₂ := z₂) hα
    (fun hx => (hne hx).elim)
  simpa using h

/-- **A program is a deterministic strategy**: after any common prefix of two runs from
the same state, either both have stopped with the same outcome, or both ask the same next
question. The strongest form of "deterministic given the transcript"; subsumes
`Exec.prefix_unique`. -/
theorem Exec.coherent {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂) :
    Coh τ₁ (s₁, t₁, d₁, p₁) τ₂ (s₂, t₂, d₂, p₂) := by
  induction h₁ generalizing τ₂ s₂ t₂ d₂ p₂ with
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      refine Coh_append (ih₁ h₁') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      exact (ih₂ h₂').mono fun hy => by cases hy; rfl
  | query =>
    cases h₂ with
    | query =>
      refine Coh_single rfl rfl fun hq => ?_
      simp only [Query.mk.injEq] at hq
      rw [hq.2.2]
  | ifNZ_true h _ ih =>
    cases h₂ with
    | ifNZ_true _ h' => exact (ih h').mono fun hy => by cases hy; rfl
    | ifNZ_false h' _ => exact absurd h' h
  | ifNZ_false h _ ih =>
    cases h₂ with
    | ifNZ_true h' _ => exact absurd h h'
    | ifNZ_false _ h' => exact (ih h').mono fun hy => by cases hy; rfl
  | while_done _ hz ihg =>
    cases h₂ with
    | while_done hg' _ => exact (ihg hg').mono fun hy => by cases hy; rfl
    | while_step hg' hnz' _ _ =>
      rw [List.append_assoc]
      refine Coh_stop_left (ihg hg') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact hnz' hz
  | while_step _ hnz _ _ ihg ihb ihl =>
    cases h₂ with
    | while_done hg' hz' =>
      rw [List.append_assoc]
      refine Coh_stop_right (ihg hg') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact hnz hz'
    | while_step hg' _ hb' hl' =>
      rw [List.append_assoc, List.append_assoc]
      refine Coh_append (ihg hg') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      refine Coh_append (ihb hb') fun hy => ?_
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hy
      exact (ihl hl').mono fun hz => by cases hz; rfl
  | _ => cases h₂; exact Coh_nil rfl

/-! ### Time is unobservable; transcripts and interfaces -/

/-- Programs cannot observe elapsed time: changing every instruction price preserves
termination, the final state, both memory costs, and the transcript. -/
theorem Exec.withCostModel {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (C' : CostModel) :
    ∃ t', Exec S C' c s τ s' t' d p := by
  induction h with
  | seq _ _ ih₁ ih₂ => obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; exact ⟨_, .seq h₁ h₂⟩
  | query ha hd hn hans => exact ⟨_, .query ha hd hn hans⟩
  | ifNZ_true hn _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .ifNZ_true hn h⟩
  | ifNZ_false hz _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .ifNZ_false hz h⟩
  | while_done _ hz ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .while_done h hz⟩
  | while_step _ hn _ _ ihg ihb ihl =>
    obtain ⟨_, hg⟩ := ihg; obtain ⟨_, hb⟩ := ihb; obtain ⟨_, hl⟩ := ihl
    exact ⟨_, .while_step hg hn hb hl⟩
  | memLoad h => exact ⟨_, .memLoad h⟩
  | memStore h => exact ⟨_, .memStore h⟩
  | memPush h => exact ⟨_, .memPush h⟩
  | skip => exact ⟨_, .skip⟩
  | imm => exact ⟨_, .imm⟩
  | mov => exact ⟨_, .mov⟩
  | un => exact ⟨_, .un⟩
  | bin => exact ⟨_, .bin⟩
  | memAlloc => exact ⟨_, .memAlloc⟩
  | memAllocI => exact ⟨_, .memAllocI⟩
  | memFree => exact ⟨_, .memFree⟩
  | memLen => exact ⟨_, .memLen⟩
  | memPop => exact ⟨_, .memPop⟩

/-- Query-free code has the empty transcript. -/
theorem Exec.transcript_nil_of_queryFree {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hc : c.QueryFree) : τ = [] := by
  induction h <;> simp_all [Stmt.QueryFree, Stmt.UsesOnly]

/-- Sequencing two runs with empty transcripts: a run with empty transcript. -/
theorem Exec.seq_nil {c₁ c₂ : Stmt ι w} {s s₁ s₂ : State w} {t₁ t₂ : ℕ} {d₁ p₁ d₂ p₂ : ℤ}
    (h₁ : Exec S C c₁ s [] s₁ t₁ d₁ p₁) (h₂ : Exec S C c₂ s₁ [] s₂ t₂ d₂ p₂) :
    Exec S C (c₁ ;; c₂) s [] s₂ (t₁ + t₂) (d₁ + d₂) (max p₁ (d₁ + p₂)) := by
  have h := Exec.seq h₁ h₂
  rwa [List.append_nil] at h

/-- A loop iteration whose parts have empty transcripts has an empty transcript. -/
theorem Exec.while_step_nil {g b : Stmt ι w} {c : Reg} {s s₁ s₂ s₃ : State w}
    {tg tb tl : ℕ} {dg pg db pb dl pl : ℤ}
    (hg : Exec S C g s [] s₁ tg dg pg) (hc : s₁.regs c ≠ 0) (hb : Exec S C b s₁ [] s₂ tb db pb)
    (hl : Exec S C (.whileNZ g c b) s₂ [] s₃ tl dl pl) :
    Exec S C (.whileNZ g c b) s [] s₃ (tg + C.branch + tb + tl) (dg + db + dl)
      (max pg (dg + max pb (db + pl))) := by
  have h := Exec.while_step hg hc hb hl
  rwa [List.append_nil, List.append_nil] at h

/-- **The interface is irrelevant to query-free behaviour.** A run with the empty
transcript executes no call, so it is a run against every interface. This is what lets
deterministic code, written generically in `ι`, carry its specifications into every
oracle world. -/
theorem Exec.respec {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C c s τ s' t d p) (hτ : τ = []) (S' : OSpec ι) :
    Exec S' C c s [] s' t d p := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp hτ
    exact (ih₁ h1).seq_nil (ih₂ h2)
  | query => cases hτ
  | ifNZ_true hn _ ih => exact .ifNZ_true hn (ih hτ)
  | ifNZ_false hz _ ih => exact .ifNZ_false hz (ih hτ)
  | while_done _ hz ih => exact .while_done (ih hτ) hz
  | while_step _ hn _ _ ihg ihb ihl =>
    obtain ⟨h12, h3⟩ := List.append_eq_nil_iff.mp hτ
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h12
    exact Exec.while_step_nil (ihg h1) hn (ihb h2) (ihl h3)
  | memLoad h => exact .memLoad h
  | memStore h => exact .memStore h
  | memPush h => exact .memPush h
  | skip => exact .skip
  | imm => exact .imm
  | mov => exact .mov
  | un => exact .un
  | bin => exact .bin
  | memAlloc => exact .memAlloc
  | memAllocI => exact .memAllocI
  | memFree => exact .memFree
  | memLen => exact .memLen
  | memPop => exact .memPop

/-- Every recorded call was well-shaped: it sent exactly `S.dom o` words and received
exactly `S.cod o`. -/
theorem Exec.query_arity {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) :
    ∀ q ∈ τ, q.arg.length = S.dom q.o ∧ q.ans.length = S.cod q.o := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ih₁ q hq
    · exact ih₂ q hq
  | query ha _ _ hans =>
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨by simpa using ha, hans⟩
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih | while_done _ _ ih => exact ih
  | while_step _ _ _ _ ihg ihb ihl =>
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact ihg q hq
    · exact ihb q hq
    · exact ihl q hq
  | _ => intro q hq; simp at hq

/-- Every recorded call is at a port the program text uses. -/
theorem Exec.usesOnly {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {P : ι → Prop} (h : Exec S C c s τ s' t d p) (hc : c.UsesOnly P) :
    ∀ q ∈ τ, P q.o := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ih₁ hc.1 q hq
    · exact ih₂ hc.2 q hq
  | query =>
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact hc
  | ifNZ_true _ _ ih => exact ih hc.1
  | ifNZ_false _ _ ih => exact ih hc.2
  | while_done _ _ ih => exact ih hc.1
  | while_step _ _ _ _ ihg ihb ihl =>
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact ihg hc.1 q hq
    · exact ihb hc.2 q hq
    · exact ihl hc q hq
  | _ => intro q hq; simp at hq

/-! ### Renaming ports -/

/-- A run against the restricted interface is, renamed, a run of the renamed program. -/
theorem Exec.mapO {S' : OSpec κ} (e : ι → κ) {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec (S'.comap e) C c s τ s' t d p) :
    Exec S' C (c.mapO e) s (τ.map (Query.map e)) s' t d p := by
  induction h with
  | seq _ _ ih₁ ih₂ => rw [List.map_append]; exact .seq ih₁ ih₂
  | query ha hd hn hans => exact .query ha hd hn hans
  | ifNZ_true hn _ ih => exact .ifNZ_true hn ih
  | ifNZ_false hz _ ih => exact .ifNZ_false hz ih
  | while_done _ hz ih => exact .while_done ih hz
  | while_step _ hn _ _ ihg ihb ihl =>
    rw [List.map_append, List.map_append]; exact .while_step ihg hn ihb ihl
  | memLoad h => exact .memLoad h
  | memStore h => exact .memStore h
  | memPush h => exact .memPush h
  | skip => exact .skip
  | imm => exact .imm
  | mov => exact .mov
  | un => exact .un
  | bin => exact .bin
  | memAlloc => exact .memAlloc
  | memAllocI => exact .memAllocI
  | memFree => exact .memFree
  | memLen => exact .memLen
  | memPop => exact .memPop

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Every run of a renamed program is a renamed run of the original, against the
restricted interface. -/
theorem Exec.of_mapO {S' : OSpec κ} (e : ι → κ) {c : Stmt ι w}
    {s s' : State w} {τ' : Transcript κ w} {t : ℕ} {d p : ℤ}
    (h : Exec S' C (c.mapO e) s τ' s' t d p) :
    ∃ τ, τ' = τ.map (Query.map e) ∧ Exec (S'.comap e) C c s τ s' t d p := by
  generalize hc : c.mapO e = c' at h
  induction h generalizing c with
  | seq _ _ ih₁ ih₂ =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.seq.injEq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨τ₁, rfl, e₁⟩ := ih₁ h1
    obtain ⟨τ₂, rfl, e₂⟩ := ih₂ h2
    exact ⟨τ₁ ++ τ₂, by simp, .seq e₁ e₂⟩
  | query ha hd hn hans =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.query.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨[_], rfl, .query ha hd hn hans⟩
  | ifNZ_true hn _ ih =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.ifNZ.injEq] at hc
    obtain ⟨rfl, h1, -⟩ := hc
    obtain ⟨τ, rfl, e₁⟩ := ih h1
    exact ⟨τ, rfl, .ifNZ_true hn e₁⟩
  | ifNZ_false hz _ ih =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.ifNZ.injEq] at hc
    obtain ⟨rfl, -, h2⟩ := hc
    obtain ⟨τ, rfl, e₁⟩ := ih h2
    exact ⟨τ, rfl, .ifNZ_false hz e₁⟩
  | while_done _ hz ih =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.whileNZ.injEq] at hc
    obtain ⟨h1, rfl, -⟩ := hc
    obtain ⟨τ, rfl, e₁⟩ := ih h1
    exact ⟨τ, rfl, .while_done e₁ hz⟩
  | while_step _ hn _ _ ihg ihb ihl =>
    cases c with
    | whileNZ g cc b =>
      simp only [Stmt.mapO, Stmt.whileNZ.injEq] at hc
      obtain ⟨h1, rfl, h3⟩ := hc
      obtain ⟨τg, rfl, eg⟩ := ihg h1
      obtain ⟨τb, rfl, eb⟩ := ihb h3
      obtain ⟨τl, rfl, el⟩ := ihl (c := .whileNZ g cc b) (by simp [Stmt.mapO, h1, h3])
      exact ⟨τg ++ τb ++ τl, by simp, .while_step eg hn eb el⟩
    | _ => simp [Stmt.mapO] at hc
  | _ =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq] at hc <;>
      (cases hc; exact ⟨[], rfl, by constructor <;> assumption⟩)

/-! ### Memory and time -/

/-- The peak never dips below the start level. -/
theorem Exec.peak_nonneg {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) : 0 ≤ p := by
  induction h <;> omega

/-- The net change is bounded by the peak. -/
theorem Exec.net_le_peak {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) : d ≤ p := by
  induction h <;> omega

/-- The induction core of `Exec.peak_le_time`: both memory indices bounded by the
running time in one induction, since the `seq`/`whileNZ` peak algebra needs the net
bound of the prefix to bound the peak of the whole. -/
theorem Exec.net_and_peak_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : 1 ≤ C.allocPerWord) :
    d ≤ (t : ℤ) ∧ p ≤ (t : ℤ) := by
  induction h with
  | @memAlloc b n s =>
    have := Nat.le_mul_of_pos_right (s.regs n).toNat (show 0 < C.allocPerWord by omega)
    constructor <;> push_cast <;> omega
  | @memAllocI b n s =>
    have := Nat.le_mul_of_pos_right n (show 0 < C.allocPerWord by omega)
    constructor <;> push_cast <;> omega
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := ih₁; obtain ⟨h₃, h₄⟩ := ih₂
    constructor <;> push_cast <;> omega
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih; constructor <;> push_cast <;> omega
  | while_done _ _ ihg =>
    obtain ⟨h₁, h₂⟩ := ihg; constructor <;> push_cast <;> omega
  | while_step _ _ _ _ ihg ihb ihl =>
    obtain ⟨h₁, h₂⟩ := ihg; obtain ⟨h₃, h₄⟩ := ihb; obtain ⟨h₅, h₆⟩ := ihl
    constructor <;> push_cast <;> omega
  | _ => constructor <;> omega

/-- Peak memory is bounded by running time. In any model charging at least one time
unit per acquired word (`1 ≤ C.allocPerWord`, true of both shipped tables), no
execution's live-memory peak exceeds its running time, so one certificate covers
both resources. Oracle calls acquire no machine memory. The register-side counterpart
is `Stmt.Straight.regPeak₀_le` (`Liveness.lean`). -/
theorem Exec.peak_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : 1 ≤ C.allocPerWord) : p ≤ (t : ℤ) :=
  (h.net_and_peak_le_time hC).2

/-- Corollary of `Exec.peak_le_time`: the net live-memory change is bounded by the
running time as well. -/
theorem Exec.net_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : 1 ≤ C.allocPerWord) : d ≤ (t : ℤ) :=
  (h.net_and_peak_le_time hC).1

/-- `Exec.peak_le_time` under the packaged `CostModel.Admissible` hypothesis
(satisfied by both shipped tables: `CostModel.unit.admissible`,
`CostModel.cycles.admissible`). -/
theorem Exec.peak_le_time_admissible {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : C.Admissible) : p ≤ (t : ℤ) :=
  h.peak_le_time hC.allocPerWord

/-- `Exec.net_le_time` under the packaged `CostModel.Admissible` hypothesis. -/
theorem Exec.net_le_time_admissible {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : C.Admissible) : d ≤ (t : ℤ) :=
  h.net_le_time hC.allocPerWord

/-- **The calls are paid for.** Every call costs one unit, so the number of oracle calls
of a run is at most its running time, in every table. -/
theorem Exec.length_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) : τ.length ≤ t := by
  induction h with
  | seq _ _ ih₁ ih₂ => simp only [List.length_append]; omega
  | query => simp
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih => omega
  | while_done _ _ ih => omega
  | while_step _ _ _ _ ihg ihb ihl => simp only [List.length_append]; omega
  | _ => simp

/-! ### Framing: which registers and buffers a statement can touch

The replacement for separation logic. Both are computed syntactically, hence
decidable, hence dischargeable by `simp`/`decide` on concrete code. -/

/-- `c.Writes r`: `c` may assign register `r`'s *value*. A call writes its destination
registers. -/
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

/-! Build performance: pre-realize the `Stmt.Writes`/`Stmt.Touches` unfolding
lemmas here at the definition site (realizations made inside a retained theorem
ship in the `.olean`), so importing modules that `simp only [Stmt.Touches]` do
not each re-prove them. -/
set_option linter.unusedSimpArgs false in
private theorem Writes_Touches_eq_lemmas_realized : True := by
  simp -failIfUnchanged only [Stmt.Writes, Stmt.Touches]

@[simp] theorem Writes_skip (r : Reg) : (Stmt.skip (ι := ι) (w := w)).Writes r ↔ False :=
  Iff.rfl
@[simp] theorem Writes_seq (c₁ c₂ : Stmt ι w) (r : Reg) :
    (c₁ ;; c₂).Writes r ↔ c₁.Writes r ∨ c₂.Writes r := Iff.rfl
@[simp] theorem Writes_query (o : ι) (dsts args : List Reg) (r : Reg) :
    (Stmt.query (w := w) o dsts args).Writes r ↔ r ∈ dsts := Iff.rfl
@[simp] theorem Touches_skip (b : BufId) : (Stmt.skip (ι := ι) (w := w)).Touches b ↔ False :=
  Iff.rfl
@[simp] theorem Touches_seq (c₁ c₂ : Stmt ι w) (b : BufId) :
    (c₁ ;; c₂).Touches b ↔ c₁.Touches b ∨ c₂.Touches b := Iff.rfl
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

/-- Register frame rule: a register `c` does not write keeps its value, whatever the
oracles answer. -/
theorem Exec.frame_reg {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {r : Reg} (h : Exec S C c s τ s' t d p) (hr : ¬ c.Writes r) :
    s'.regs r = s.regs r := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Writes_seq, not_or] at hr
    rw [ih₂ hr.2, ih₁ hr.1]
  | query => exact regs_setRegs_of_not_mem _ _ hr
  | imm | mov | un | bin | memLen | memLoad => exact regs_setReg_ne _ _ hr
  | memAlloc | memAllocI | memFree | memStore | memPush | memPop => rfl
  | ifNZ_true _ _ ih => exact ih fun hh => hr (Or.inl hh)
  | ifNZ_false _ _ ih => exact ih fun hh => hr (Or.inr hh)
  | while_done _ _ ihg => exact ihg fun hh => hr (Or.inl hh)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hr, ihb fun hh => hr (Or.inr hh), ihg fun hh => hr (Or.inl hh)]

/-- Buffer frame rule: a separation-logic frame with a decidable side condition
instead of an entailment. -/
theorem Exec.frame_buf {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {b : BufId} (h : Exec S C c s τ s' t d p) (hb : ¬ c.Touches b) :
    s'.bufs b = s.bufs b := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Touches_seq, not_or] at hb
    rw [ih₂ hb.2, ih₁ hb.1]
  | query => exact congrFun (bufs_setRegs _ _ _) b
  | imm | mov | un | bin | memLen | memLoad => rfl
  | memStore | memPush | memPop => exact bufs_setBuf_ne _ _ hb
  | memAlloc | memAllocI | memFree => exact bufs_allocBuf_ne _ _ hb
  | ifNZ_true _ _ ih => exact ih fun hh => hb (Or.inl hh)
  | ifNZ_false _ _ ih => exact ih fun hh => hb (Or.inr hh)
  | while_done _ _ ihg => exact ihg fun hh => hb (Or.inl hh)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hb, ihb fun hh => hb (Or.inr hh), ihg fun hh => hb (Or.inl hh)]

/-- Capacity frame rule: an untouched buffer keeps its reserved capacity too. -/
theorem Exec.frame_cap {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {b : BufId} (h : Exec S C c s τ s' t d p) (hb : ¬ c.Touches b) :
    s'.caps b = s.caps b := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Touches_seq, not_or] at hb
    rw [ih₂ hb.2, ih₁ hb.1]
  | query => exact congrFun (caps_setRegs _ _ _) b
  | imm | mov | un | bin | memLen | memLoad => rfl
  | memStore | memPush | memPop => rfl
  | memAlloc | memAllocI | memFree => exact caps_allocBuf_ne _ _ hb
  | ifNZ_true _ _ ih => exact ih fun hh => hb (Or.inl hh)
  | ifNZ_false _ _ ih => exact ih fun hh => hb (Or.inr hh)
  | while_done _ _ ihg => exact ihg fun hh => hb (Or.inl hh)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hb, ihb fun hh => hb (Or.inr hh), ihg fun hh => hb (Or.inl hh)]

/-! ### Unit time, precisely

A statement with no branches costs a syntactically-determined number of time units,
for *every* input state and every oracle answer: nothing in the machine makes an
instruction cheaper or more expensive depending on data. -/

/-- No `ifNZ`, no `whileNZ`, no *dynamic* `memAlloc`: the three constructs whose time
depends on the state. `memAllocI` is straight, its per-word charge being a function
of the syntax, and so is a call, priced `1`. -/
def Stmt.Straight : Stmt ι w → Prop
  | .seq c₁ c₂ => c₁.Straight ∧ c₂.Straight
  | .memAlloc .. => False
  | .ifNZ .. => False
  | .whileNZ .. => False
  | _ => True

/-- No `whileNZ` and no dynamic `memAlloc` anywhere; `ifNZ` is allowed, with both
branches loop-free. For such code `staticTime` is an upper bound on every execution
(`Exec.time_le_staticTime_of_loopFree`). The dynamic `memAlloc` is excluded for the
same reason as loops: its charge depends on the runtime capacity. -/
def Stmt.LoopFree : Stmt ι w → Prop
  | .seq c₁ c₂ => c₁.LoopFree ∧ c₂.LoopFree
  | .memAlloc .. => False
  | .ifNZ _ thn els => thn.LoopFree ∧ els.LoopFree
  | .whileNZ .. => False
  | _ => True

/-- `c` acquires no live memory anywhere, branches and loops included: no
`memAlloc`/`memAllocI`. `memFree` is allowed, as it only ever decreases live memory,
which is what `Exec.allocFree_space`'s `d ≤ 0 ∧ p ≤ 0` certifies. A call acquires no
machine memory. -/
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

/-- The syntactic running time of a branch-free statement, exact for `Straight` code
(`straight_time_eq`). For `ifNZ` it is the upper-bound shape `branch + max`, proved
safe for loop-free code by `Exec.time_le_staticTime_of_loopFree`. A call costs `1`.

Two ways to misuse it: on `whileNZ` it returns 0, so a number quoted for looping
code bounds nothing; on the *dynamic* `memAlloc` it returns the base `C.memAlloc`
and under-reports, since the real charge adds `cap * C.allocPerWord` for a runtime
capacity no function of the syntax can know. At the API surface use `staticTime?`,
which returns `none` unless the number is exact, or pair this with a
`Stmt.Straight` (exact) or `Stmt.LoopFree` (upper bound) proof. Bounds for looping
or dynamically-allocating code come from the `Triple` logic. -/
def Stmt.staticTime (C : CostModel) : Stmt ι w → ℕ
  | .skip => 0
  | .seq c₁ c₂ => c₁.staticTime C + c₂.staticTime C
  | .query .. => 1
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

/-- Renaming ports does not change the static time. -/
@[simp] theorem Stmt.staticTime_mapO (C : CostModel) (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).staticTime C = c.staticTime C := by
  induction c <;> simp_all [Stmt.mapO, Stmt.staticTime]

/-- Branch-free code runs in constant time: the running time is a function of the
syntax alone, never of the state or the oracle answers. -/
theorem Exec.straight_time_eq {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hs : c.Straight) : t = c.staticTime C := by
  induction h with
  | seq _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) (ih₁ hs.1) (ih₂ hs.2)
  | memAlloc | ifNZ_true | ifNZ_false | while_done | while_step => exact hs.elim
  | _ => rfl

/-- Loop-free code is bounded by its static time. With `ifNZ` in play the time is no
longer exact, since the branches may cost different amounts, but `staticTime`'s
`branch + max` shape bounds every execution. -/
theorem Exec.time_le_staticTime_of_loopFree {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hl : c.LoopFree) : t ≤ c.staticTime C := by
  induction h with
  | seq _ _ ih₁ ih₂ => exact Nat.add_le_add (ih₁ hl.1) (ih₂ hl.2)
  | ifNZ_true _ _ ih =>
    exact Nat.add_le_add_left ((ih hl.1).trans (le_max_left _ _)) _
  | ifNZ_false _ _ ih =>
    exact Nat.add_le_add_left ((ih hl.2).trans (le_max_right _ _)) _
  | memAlloc | while_done | while_step => exact hl.elim
  | _ => exact le_rfl

/-- Memory only ever enters through `memAlloc`/`memAllocI`, so alloc-free code,
straight-line or not, has non-positive net and zero peak growth. `memFree` may make
the net strictly negative. -/
theorem Exec.allocFree_space {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (ha : c.AllocFree) :
    d ≤ 0 ∧ p ≤ 0 := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := ih₁ ha.1
    obtain ⟨h3, h4⟩ := ih₂ ha.2
    omega
  | memAlloc | memAllocI => exact ha.elim
  | ifNZ_true _ _ ih => obtain ⟨h1, h2⟩ := ih ha.1; omega
  | ifNZ_false _ _ ih => obtain ⟨h1, h2⟩ := ih ha.2; omega
  | while_done _ _ ihg => obtain ⟨h1, h2⟩ := ihg ha.1; omega
  | while_step _ _ _ _ ihg ihb ihl =>
    obtain ⟨h1, h2⟩ := ihg ha.1
    obtain ⟨h3, h4⟩ := ihb ha.2
    obtain ⟨h5, h6⟩ := ihl ha
    omega
  | _ => omega

/-- Corollary: two runs of the same branch-free program take the same time, whatever
their inputs and whatever the oracles answer. This is data-independence of the abstract
time counter, an ingredient of a constant-time argument, not by itself a side-channel
guarantee. -/
theorem Exec.straight_data_independent {c : Stmt ι w}
    {s₁ s₁' s₂ s₂' : State w} {τ₁ τ₂ : Transcript ι w} {t₁ t₂ : ℕ} {d₁ p₁ d₂ p₂ : ℤ}
    (h₁ : Exec S C c s₁ τ₁ s₁' t₁ d₁ p₁) (h₂ : Exec S C c s₂ τ₂ s₂' t₂ d₂ p₂)
    (hs : c.Straight) : t₁ = t₂ :=
  (h₁.straight_time_eq hs).trans (h₂.straight_time_eq hs).symm

/-- The static running time as a *partial* function, and the safe way to quote a
static time. `some n` exactly when the statement is straight-line with static time
`n`, in which case every execution takes exactly `n` time units
(`Exec.staticTime?_time_eq`); `none` as soon as an `ifNZ`, a `whileNZ` or a dynamic
`memAlloc` appears. Unlike the raw `staticTime` it cannot silently return a
meaningless number, since it mirrors the fragment on which `straight_time_eq` holds
(`staticTime?_eq_some`). -/
def Stmt.staticTime? (C : CostModel) : Stmt ι w → Option ℕ
  | .seq c₁ c₂ => (c₁.staticTime? C).bind fun t₁ => (c₂.staticTime? C).map (t₁ + ·)
  | .memAlloc .. => none
  | .ifNZ .. => none
  | .whileNZ .. => none
  | c => some (c.staticTime C)

/-- `staticTime?` characterised: it returns `some n` precisely when the statement is
straight-line with static time `n`. -/
theorem Stmt.staticTime?_eq_some {C : CostModel} {c : Stmt ι w} {n : ℕ} :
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
theorem Stmt.Straight.staticTime?_eq {c : Stmt ι w} (hs : c.Straight) (C : CostModel) :
    c.staticTime? C = some (c.staticTime C) :=
  Stmt.staticTime?_eq_some.mpr ⟨hs, rfl⟩

/-- Whenever `staticTime?` returns a number, that number is the exact running time of
every execution, on every input and every oracle answer. The `Option`-valued API needs
no side condition: `some` already certifies straightness. -/
theorem Exec.staticTime?_time_eq {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t n : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hn : c.staticTime? C = some n) :
    t = n := by
  obtain ⟨hs, rfl⟩ := Stmt.staticTime?_eq_some.mp hn
  exact h.straight_time_eq hs

/-! ### Absolute live memory: well-formed states and `liveMem`

`Exec` defines the indices `d` and `p` for *arbitrary* start states, including
adversarial ones where they have no physical reading. A state claiming a huge
unbacked `caps b` would let `memFree b ;; memAlloc b' n` fund a large allocation at
certified peak 0 (phantom credit), and a state with `(s.bufs b).size > s.caps b`
stores data the metric never charged (hidden storage). No such state is reachable
from an honest start: `State.WellFormed` (fill within reserved capacity, finitely
many reservations) holds for `State.init` and is preserved by every execution
(`Exec.wellFormed_preserved`). Over such states the *absolute* footprint
`State.liveMem`, the sum of reserved buffer capacities, is well defined
(`liveMem_eq_of_supportBound`) and the profile is pinned to it exactly:

* the net change is exact: `liveMem s' = liveMem s + d` (`Exec.liveMem_eq`);
* the final state is within the peak (`Exec.liveMem_le_peak`), and so is every
  intermediate state (`Exec.reaches_liveMem_le_peak`, with `Reaches` enumerating
  the states an execution passes through);
* `memFree` credits only capacity genuinely present in the footprint
  (`Exec.memFree_credit_le`).

So from a well-formed state, `p` is an absolute high-water mark on physical memory
above the start level, not growth relative to an arbitrary baseline. The metric is
machine memory: whatever an oracle keeps is outside it. -/

/-- `B` is a *support bound* for `s`: every buffer at or above `B` has no reserved
capacity. The absolute footprint of such a state is `s.liveMem B`, and the choice
of bound does not matter (`liveMem_eq_of_supportBound`). -/
def State.SupportBound (s : State w) (B : ℕ) : Prop :=
  ∀ b, B ≤ b → s.caps b = 0

/-- A support bound stays one at any larger bound. -/
theorem State.SupportBound.mono {s : State w} {B B' : ℕ} (hs : s.SupportBound B)
    (hB : B ≤ B') : s.SupportBound B' :=
  fun b hb => hs b (hB.trans hb)

/-- The states the memory accounting is *about*: every buffer's filled prefix fits
inside its reserved capacity, so no data goes uncharged, and only finitely many
buffers are reserved, so total live memory is well defined. Holds for `State.init`
and is preserved by execution (`Exec.wellFormed_preserved`). -/
structure State.WellFormed (s : State w) : Prop where
  /-- Storage never exceeds what was reserved (and charged). -/
  size_le_cap : ∀ b, (s.bufs b).size ≤ s.caps b
  /-- Finite support: beyond some bound, no capacity is reserved. -/
  finite : ∃ B, s.SupportBound B

/-- The initial state is well-formed: nothing stored, nothing reserved. -/
theorem State.init_wellFormed : (State.init w).WellFormed where
  size_le_cap _ := Nat.le_refl 0
  finite := ⟨0, fun _ _ => rfl⟩

/-- A strict upper bound on every buffer name occurring in `c`. Buffer names are
syntax, so this is a static quantity; in particular `c` cannot touch a buffer at or
above `c.memBound` (`Stmt.touches_lt_memBound`). -/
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

/-- Renaming ports does not change the buffer names. -/
@[simp] theorem Stmt.memBound_mapO (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).memBound = c.memBound := by
  induction c <;> simp_all [Stmt.mapO, Stmt.memBound]

/-- Convert the syntactic bound into the touch-bound hypothesis the `liveMem`
theorems take. -/
theorem Stmt.touches_lt_of_memBound_le {c : Stmt ι w} {B : ℕ} (hB : c.memBound ≤ B) :
    ∀ b, c.Touches b → b < B :=
  fun _ ht => lt_of_lt_of_le (touches_lt_memBound ht) hB

/-- Preservation of the storage-within-capacity invariant; the induction core of
`Exec.wellFormed_preserved`. `memPush` demands free capacity (its `size < cap`
hypothesis is exactly what keeps the invariant alive), `memAlloc`/`memFree` install an
empty array along with the new capacity, and no other instruction grows a buffer. -/
theorem Exec.sizes_le_caps {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hs : ∀ b, (s.bufs b).size ≤ s.caps b) :
    ∀ b, (s'.bufs b).size ≤ s'.caps b := by
  induction h with
  | skip => exact hs
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hs)
  | query => simpa using hs
  | imm | mov | un | bin | memLen | memLoad => exact hs
  | @memAlloc b n s =>
    intro b'
    by_cases hb : b' = b
    · subst hb; simp
    · simp only [bufs_allocBuf_ne _ _ hb, caps_allocBuf_ne _ _ hb]; exact hs b'
  | @memAllocI b n s =>
    intro b'
    by_cases hb : b' = b
    · subst hb; simp
    · simp only [bufs_allocBuf_ne _ _ hb, caps_allocBuf_ne _ _ hb]; exact hs b'
  | @memFree b s =>
    intro b'
    by_cases hb : b' = b
    · subst hb; simp
    · simp only [bufs_allocBuf_ne _ _ hb, caps_allocBuf_ne _ _ hb]; exact hs b'
  | @memStore b i src s hlt =>
    intro b'
    by_cases hb : b' = b
    · subst hb; simp only [bufs_setBuf_self, caps_setBuf, Array.size_set]; exact hs b'
    · simp only [bufs_setBuf_ne _ _ hb, caps_setBuf]; exact hs b'
  | @memPush b src s hlt =>
    intro b'
    by_cases hb : b' = b
    · subst hb; simp only [bufs_setBuf_self, caps_setBuf, Array.size_push]; omega
    · simp only [bufs_setBuf_ne _ _ hb, caps_setBuf]; exact hs b'
  | @memPop b s =>
    intro b'
    by_cases hb : b' = b
    · subst hb
      simp only [bufs_setBuf_self, caps_setBuf, Array.size_pop]
      have := hs b'
      omega
    · simp only [bufs_setBuf_ne _ _ hb, caps_setBuf]; exact hs b'
  | ifNZ_true _ _ ih => exact ih hs
  | ifNZ_false _ _ ih => exact ih hs
  | while_done _ _ ihg => exact ihg hs
  | while_step _ _ _ _ ihg ihb ihl => exact ihl (ihb (ihg hs))

/-- A support bound survives execution: capacities only change at buffers named in
`c`, all of which lie below the bound. -/
theorem Exec.supportBound_preserved {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} {B : ℕ} (h : Exec S C c s τ s' t d p)
    (hc : ∀ b, c.Touches b → b < B)
    (hs : s.SupportBound B) : s'.SupportBound B := by
  intro b hb
  rw [h.frame_cap fun ht => Nat.lt_irrefl b (Nat.lt_of_lt_of_le (hc b ht) hb)]
  exact hs b hb

/-- Preservation of well-formedness. With `State.init_wellFormed`, every state
reachable from the initial state is well-formed, so the memory profile of an
execution from an honest start reads as physical memory (`Exec.liveMem_eq`,
`Exec.reaches_liveMem_le_peak`). -/
theorem Exec.wellFormed_preserved {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hwf : s.WellFormed) :
    s'.WellFormed where
  size_le_cap := h.sizes_le_caps hwf.size_le_cap
  finite := by
    obtain ⟨B, hB⟩ := hwf.finite
    exact ⟨max B c.memBound,
      h.supportBound_preserved
        (Stmt.touches_lt_of_memBound_le (Nat.le_max_right _ _))
        (hB.mono (Nat.le_max_left _ _))⟩

/-- Absolute live memory below `B`: the words reserved by buffers `0, …, B - 1`.
For `B` a support bound this is the state's entire footprint, independent of the
choice of `B` (`liveMem_eq_of_supportBound`). Defined by recursion on `B` (rather
than a `Finset` sum) so that the update lemmas prove by `induction`/`omega`. -/
def State.liveMem (s : State w) : ℕ → ℕ
  | 0 => 0
  | B + 1 => s.liveMem B + s.caps B

@[simp] theorem liveMem_setReg (s : State w) (r : Reg) (v : Word w) (B : ℕ) :
    (s.setReg r v).liveMem B = s.liveMem B := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [State.liveMem, ih, caps_setReg]

@[simp] theorem liveMem_setRegs (s : State w) (ds : List Reg) (vs : List (Word w)) (B : ℕ) :
    (s.setRegs ds vs).liveMem B = s.liveMem B := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [State.liveMem, ih, caps_setRegs]

@[simp] theorem liveMem_setBuf (s : State w) (b : BufId) (a : Array (Word w)) (B : ℕ) :
    (s.setBuf b a).liveMem B = s.liveMem B := by
  induction B with
  | zero => rfl
  | succ B ih => simp only [State.liveMem, ih, caps_setBuf]

theorem liveMem_allocBuf_of_le (s : State w) {b : BufId} (n : ℕ) {B : ℕ}
    (hB : B ≤ b) : (s.allocBuf b n).liveMem B = s.liveMem B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    simp only [State.liveMem, ih (Nat.le_of_succ_le hB),
      caps_allocBuf_ne _ _ (Nat.ne_of_lt (Nat.lt_of_succ_le hB))]

/-- Reserving capacity `n` on buffer `b` moves the footprint by exactly the amount
`Exec.memAlloc` charges. -/
theorem liveMem_allocBuf (s : State w) {b : BufId} (n : ℕ) {B : ℕ} (hb : b < B) :
    ((s.allocBuf b n).liveMem B : ℤ) = s.liveMem B + n - s.caps b := by
  induction B with
  | zero => exact absurd hb (Nat.not_lt_zero b)
  | succ B ih =>
    rcases Nat.lt_or_ge b B with hbB | hbB
    · have := ih hbB
      simp only [State.liveMem, caps_allocBuf_ne _ _ (Nat.ne_of_gt hbB)]
      push_cast
      omega
    · have heq : b = B := Nat.le_antisymm (Nat.lt_succ_iff.mp hb) hbB
      subst heq
      simp only [State.liveMem, caps_allocBuf_self,
        liveMem_allocBuf_of_le _ _ (Nat.le_refl b)]
      push_cast
      omega

/-- Any single reserved capacity is part of the footprint; the arithmetic behind
`Exec.memFree_credit_le`. -/
theorem caps_le_liveMem (s : State w) {b B : ℕ} (hb : b < B) :
    s.caps b ≤ s.liveMem B := by
  induction B with
  | zero => exact absurd hb (Nat.not_lt_zero b)
  | succ B ih =>
    rcases Nat.lt_or_ge b B with hbB | hbB
    · exact Nat.le_trans (ih hbB) (by simp only [State.liveMem]; omega)
    · have heq : b = B := Nat.le_antisymm (Nat.lt_succ_iff.mp hb) hbB
      subst heq
      simp only [State.liveMem]
      omega

/-- Total live memory does not depend on the choice of support bound. -/
theorem liveMem_eq_of_supportBound {s : State w} {B B' : ℕ} (hs : s.SupportBound B)
    (hB : B ≤ B') : s.liveMem B' = s.liveMem B := by
  induction B', hB using Nat.le_induction with
  | base => rfl
  | succ B' hB ih =>
    simp only [State.liveMem, ih, hs B' hB, Nat.add_zero]

/-- The net index is exact: over any bound `B` covering the buffers `c` names, the
absolute footprint moves by exactly `d`, not merely by at most `d`. A `Triple` still
only certifies `d ≤ D`; the exactness is between `d` and the state. -/
theorem Exec.liveMem_eq {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {B : ℕ} (h : Exec S C c s τ s' t d p)
    (hc : ∀ b, c.Touches b → b < B) :
    (s'.liveMem B : ℤ) = s.liveMem B + d := by
  induction h with
  | skip => omega
  | seq _ _ ih₁ ih₂ =>
    rw [ih₂ (fun b hb => hc b (Or.inr hb)), ih₁ (fun b hb => hc b (Or.inl hb))]
    ring
  | query | imm | mov | un | bin | memLen | memLoad => simp
  | memAlloc => rw [liveMem_allocBuf _ _ (hc _ rfl)]; omega
  | memAllocI => rw [liveMem_allocBuf _ _ (hc _ rfl)]; omega
  | memFree => rw [liveMem_allocBuf _ _ (hc _ rfl)]; omega
  | memStore | memPush | memPop => simp
  | ifNZ_true _ _ ih => exact ih fun b hb => hc b (Or.inl hb)
  | ifNZ_false _ _ ih => exact ih fun b hb => hc b (Or.inr hb)
  | while_done _ _ ihg => exact ihg fun b hb => hc b (Or.inl hb)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hc, ihb (fun b hb => hc b (Or.inr hb)),
      ihg (fun b hb => hc b (Or.inl hb))]
    ring

/-- The final footprint stays within the peak: `liveMem s' ≤ liveMem s + p`. -/
theorem Exec.liveMem_le_peak {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {B : ℕ} (h : Exec S C c s τ s' t d p)
    (hc : ∀ b, c.Touches b → b < B) :
    (s'.liveMem B : ℤ) ≤ s.liveMem B + p := by
  have h₁ := h.liveMem_eq hc
  have h₂ := h.net_le_peak
  omega

/-- `Reaches S C c s τ m`: an execution of `c` from `s`, having received the oracle
answers recorded in `τ` so far, passes through state `m`, either the start state or a
state at an instruction boundary strictly inside the execution; the branch conditions
keep every constructor on the path actually taken. The final state is covered
separately by `Exec.liveMem_le_peak`, so together the two enumerate every state an
execution visits (`Exec.reaches_liveMem_le_peak`: along a run whose transcript extends
`τ`). -/
inductive Reaches (S : OSpec ι) (C : CostModel) :
    Stmt ι w → State w → Transcript ι w → State w → Prop where
  | start {c : Stmt ι w} {s : State w} : Reaches S C c s [] s
  | seq_left {c₁ c₂ : Stmt ι w} {s m : State w} {τ : Transcript ι w} :
      Reaches S C c₁ s τ m → Reaches S C (c₁ ;; c₂) s τ m
  | seq_right {c₁ c₂ : Stmt ι w} {s s₁ m : State w} {τ₁ τ₂ : Transcript ι w} {t₁ : ℕ}
      {d₁ p₁ : ℤ} :
      Exec S C c₁ s τ₁ s₁ t₁ d₁ p₁ → Reaches S C c₂ s₁ τ₂ m →
      Reaches S C (c₁ ;; c₂) s (τ₁ ++ τ₂) m
  | ifNZ_true {r : Reg} {thn els : Stmt ι w} {s m : State w} {τ : Transcript ι w} :
      s.regs r ≠ 0 → Reaches S C thn s τ m → Reaches S C (.ifNZ r thn els) s τ m
  | ifNZ_false {r : Reg} {thn els : Stmt ι w} {s m : State w} {τ : Transcript ι w} :
      s.regs r = 0 → Reaches S C els s τ m → Reaches S C (.ifNZ r thn els) s τ m
  | while_guard {g body : Stmt ι w} {r : Reg} {s m : State w} {τ : Transcript ι w} :
      Reaches S C g s τ m → Reaches S C (.whileNZ g r body) s τ m
  | while_body {g body : Stmt ι w} {r : Reg} {s s₁ m : State w} {τg τb : Transcript ι w}
      {tg : ℕ} {dg pg : ℤ} :
      Exec S C g s τg s₁ tg dg pg → s₁.regs r ≠ 0 → Reaches S C body s₁ τb m →
      Reaches S C (.whileNZ g r body) s (τg ++ τb) m
  | while_loop {g body : Stmt ι w} {r : Reg} {s s₁ s₂ m : State w}
      {τg τb τl : Transcript ι w} {tg tb : ℕ} {dg pg db pb : ℤ} :
      Exec S C g s τg s₁ tg dg pg → s₁.regs r ≠ 0 → Exec S C body s₁ τb s₂ tb db pb →
      Reaches S C (.whileNZ g r body) s₂ τl m →
      Reaches S C (.whileNZ g r body) s (τg ++ τb ++ τl) m

/-- A state reached inside a run cannot have consumed more of the transcript than a
complete run that its transcript extends: the program would have to be asking a question
after it stopped. -/
theorem Reaches.eq_of_exec {c : Stmt ι w} {s m : State w} {τ₀ : Transcript ι w}
    (hm : Reaches S C c s τ₀ m) {τ : Transcript ι w} {s' : State w} {t : ℕ} {d p : ℤ}
    (h : Exec S C c s τ s' t d p) {ρ : Transcript ι w} (hρ : τ ++ ρ = τ₀) : ρ = [] := by
  induction hm generalizing τ s' t d p ρ with
  | start => exact (List.append_eq_nil_iff.mp hρ).2
  | seq_left _ ih =>
    cases h with
    | seq h₁ _ =>
      have := ih h₁ (ρ := _ ++ ρ) (by rw [← List.append_assoc]; exact hρ)
      exact (List.append_eq_nil_iff.mp this).2
  | seq_right e _ ih =>
    cases h with
    | seq h₁ h₂ =>
      rw [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, -⟩ := h₁.prefix_unique e hρ
      exact ih h₂ (List.append_cancel_left hρ)
  | ifNZ_true hnz _ ih =>
    cases h with
    | ifNZ_true _ h' => exact ih h' hρ
    | ifNZ_false hz _ => exact absurd hz hnz
  | ifNZ_false hz _ ih =>
    cases h with
    | ifNZ_true hnz _ => exact absurd hz hnz
    | ifNZ_false _ h' => exact ih h' hρ
  | while_guard _ ih =>
    cases h with
    | while_done hg _ => exact ih hg hρ
    | while_step hg _ _ _ =>
      simp only [List.append_assoc] at hρ
      have := ih hg hρ
      simp only [List.append_eq_nil_iff] at this
      exact this.2.2
  | while_body eg hnz _ ih =>
    cases h with
    | while_done hg hz =>
      obtain ⟨-, rfl, -⟩ := hg.prefix_unique eg hρ
      exact absurd hz hnz
    | while_step hg _ hb _ =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, -⟩ := hg.prefix_unique eg hρ
      have := ih hb (ρ := _ ++ ρ) (List.append_cancel_left hρ)
      exact (List.append_eq_nil_iff.mp this).2
  | while_loop eg hnz eb _ ih =>
    cases h with
    | while_done hg hz =>
      rw [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := hg.prefix_unique eg hρ
      exact absurd hz hnz
    | while_step hg _ hb hl =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, -⟩ := hg.prefix_unique eg hρ
      have hρ₁ := List.append_cancel_left hρ
      obtain ⟨rfl, rfl, -⟩ := hb.prefix_unique eb hρ₁
      exact ih hl (List.append_cancel_left hρ₁)

/-- The transcript consumed to reach a state is a prefix of the transcript of every
complete run compatible with it. -/
theorem Reaches.prefix_of_exec {c : Stmt ι w} {s m : State w} {τ₀ : Transcript ι w}
    (hm : Reaches S C c s τ₀ m) {τ : Transcript ι w} {s' : State w} {t : ℕ} {d p : ℤ}
    (h : Exec S C c s τ s' t d p) {x y : Transcript ι w} (hxy : τ₀ ++ x = τ ++ y) :
    ∃ ρ, τ₀ ++ ρ = τ := by
  rcases List.append_eq_append_iff.mp hxy with ⟨a, rfl, -⟩ | ⟨c', hc, -⟩
  · exact ⟨a, rfl⟩
  · obtain rfl := hm.eq_of_exec h hc.symm
    exact ⟨[], by simpa using hc⟩

/-- The peak bounds every intermediate state: any state an execution passes through
(`Reaches`, along the run's transcript) has absolute footprint at most `p` above the
start, so `p` is the high-water mark of the whole execution, not a statement about its
endpoints. -/
theorem Exec.reaches_liveMem_le_peak {c : Stmt ι w} {s s' m : State w}
    {τ τ₀ : Transcript ι w} {t : ℕ} {d p : ℤ} {B : ℕ} (h : Exec S C c s τ s' t d p)
    (hm : Reaches S C c s τ₀ m) (hpre : ∃ ρ, τ₀ ++ ρ = τ)
    (hc : ∀ b, c.Touches b → b < B) :
    (m.liveMem B : ℤ) ≤ s.liveMem B + p := by
  obtain ⟨ρ, hρ⟩ := hpre
  induction hm generalizing τ s' t d p ρ with
  | start => have := h.peak_nonneg; omega
  | seq_left hm' ih =>
    cases h with
    | seq h₁ _ =>
      obtain ⟨ρ', hρ'⟩ := hm'.prefix_of_exec h₁ hρ
      have h1 := ih h₁ (fun b hb => hc b (Or.inl hb)) ρ' hρ'
      omega
  | seq_right hex _ ih =>
    cases h with
    | seq h₁ h₂ =>
      rw [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hex.prefix_unique h₁ hρ
      have h1 := ih h₂ (fun b hb => hc b (Or.inr hb)) ρ (List.append_cancel_left hρ)
      have h2 := Exec.liveMem_eq h₁ fun b hb => hc b (Or.inl hb)
      omega
  | ifNZ_true hnz _ ih =>
    cases h with
    | ifNZ_true _ hthn => exact ih hthn (fun b hb => hc b (Or.inl hb)) ρ hρ
    | ifNZ_false hz _ => exact absurd hz hnz
  | ifNZ_false hz _ ih =>
    cases h with
    | ifNZ_true hnz _ => exact absurd hz hnz
    | ifNZ_false _ hels => exact ih hels (fun b hb => hc b (Or.inr hb)) ρ hρ
  | while_guard hm' ih =>
    cases h with
    | while_done hg _ => exact ih hg (fun b hb => hc b (Or.inl hb)) ρ hρ
    | while_step hg _ _ _ =>
      rw [List.append_assoc] at hρ
      obtain ⟨ρ', hρ'⟩ := hm'.prefix_of_exec hg hρ
      have h1 := ih hg (fun b hb => hc b (Or.inl hb)) ρ' hρ'
      omega
  | while_body hexg hnz hm' ih =>
    cases h with
    | while_done hg hz =>
      rw [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := hexg.prefix_unique hg (hρ.trans (List.append_nil _).symm)
      exact absurd hz hnz
    | while_step hg _ hb _ =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hexg.prefix_unique hg hρ
      obtain ⟨ρ', hρ'⟩ := hm'.prefix_of_exec hb (List.append_cancel_left hρ)
      have h1 := ih hb (fun b hb' => hc b (Or.inr hb')) ρ' hρ'
      have h2 := Exec.liveMem_eq hg fun b hb' => hc b (Or.inl hb')
      omega
  | while_loop hexg hnz hexb _ ih =>
    cases h with
    | while_done hg hz =>
      simp only [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := hexg.prefix_unique hg (hρ.trans (List.append_nil _).symm)
      exact absurd hz hnz
    | while_step hg _ hb hl =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hexg.prefix_unique hg hρ
      have hρ₁ := List.append_cancel_left hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hexb.prefix_unique hb hρ₁
      have h1 := ih hl hc ρ (List.append_cancel_left hρ₁)
      have h2 := Exec.liveMem_eq hg fun b hb' => hc b (Or.inl hb')
      have h3 := Exec.liveMem_eq hb fun b hb' => hc b (Or.inr hb')
      omega

/-- No phantom credit: from any state, `memFree b` credits exactly `s.caps b`, and
that capacity is part of the current absolute footprint, so the credit `-d` never
exceeds `liveMem`. A free can neither drive the footprint negative nor fund an
allocation the profile did not pay for; by `Exec.liveMem_eq` the footprint after
`memFree b ;; memAlloc b' n` is `liveMem s - s.caps b + n`, all charged. -/
theorem Exec.memFree_credit_le {b : BufId} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {B : ℕ} (h : Exec S C (.memFree b) s τ s' t d p) (hb : b < B) :
    -d ≤ (s.liveMem B : ℤ) := by
  cases h
  have := caps_le_liveMem s hb
  omega

/-! ### The query rule, both ways -/

/-- Inversion of the query rule: a call terminates exactly on a well-shaped answer, and
then writes it into the destinations, at time `1`. -/
theorem Exec.query_iff {o : ι} {dsts args : List Reg} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} :
    Exec S C (.query o dsts args) s τ s' t d p ↔
      args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧
      ∃ ans, ans.length = S.cod o ∧ τ = [⟨o, args.map s.regs, ans⟩] ∧
        s' = s.setRegs dsts ans ∧ t = 1 ∧ d = 0 ∧ p = 0 := by
  constructor
  · intro h
    cases h with
    | query ha hd hn hans => exact ⟨ha, hd, hn, _, hans, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨ha, hd, hn, ans, hans, rfl, rfl, rfl, rfl, rfl⟩
    exact .query ha hd hn hans

/-- An ill-shaped call site has no run at all: it faults. -/
theorem Exec.not_query_of_not_wellArity {o : ι} {dsts args : List Reg} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (hw : ¬ (Stmt.query (w := w) o dsts args).WellArity S) :
    ¬ Exec S C (.query o dsts args) s τ s' t d p := by
  intro h
  obtain ⟨ha, hd, hn, -⟩ := Exec.query_iff.mp h
  exact hw ⟨ha, hd, hn⟩

/-! ## Deterministic implementations

The executable fragment of oracle implementations: a Lean function from the call (port,
argument words) and a hidden state to an answer and the next hidden state, or `none` (an
oracle abort). A fixed tape, a real hash function, a seeded sampler and an adversary
strategy with replayed coins are all `DImpl`s. Randomized implementations and transcript
weights live in the probability layer; this module stays measure-free. -/

/-- A deterministic stateful implementation of the ports `ι`, with hidden state `σ`.
`none` is an abort. -/
abbrev DImpl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → Option (List (Word w) × σ)

/-- Restrict a deterministic implementation along `e`. -/
def DImpl.comap {σ : Type} (H : DImpl κ σ w) (e : ι → κ) : DImpl ι σ w := fun o => H (e o)

/-- Two deterministic implementations side by side on paired hidden states: a call to a
left port moves only the left state, a call to a right port only the right state. -/
def DImpl.sum {σ ρ : Type} (H : DImpl ι σ w) (K : DImpl κ ρ w) : DImpl (ι ⊕ κ) (σ × ρ) w
  | .inl o, x, st => (H o x st.1).map fun p => (p.1, (p.2, st.2))
  | .inr o, x, st => (K o x st.2).map fun p => (p.1, (st.1, p.2))

/-- The implementation that answers nothing: every call aborts. Its runs are exactly the
query-free runs (`DImpl.replay_abort`). -/
def DImpl.abort : DImpl ι Unit w := fun _ _ _ => none

/-- Replay a transcript against a deterministic implementation: the final hidden state if
every recorded answer is the one the implementation gives, `none` otherwise. -/
def DImpl.replay {σ : Type} (H : DImpl ι σ w) : σ → Transcript ι w → Option σ
  | st, [] => some st
  | st, q :: τ =>
    match H q.o q.arg st with
    | some (a, st₁) => if a = q.ans then H.replay st₁ τ else none
    | none => none

section replay

variable {σ : Type}

@[simp] theorem DImpl.replay_nil (H : DImpl ι σ w) (st : σ) : H.replay st [] = some st := rfl

theorem DImpl.replay_cons (H : DImpl ι σ w) (st : σ) (q : Query ι w) (τ : Transcript ι w) :
    H.replay st (q :: τ) =
      match H q.o q.arg st with
      | some (a, st₁) => if a = q.ans then H.replay st₁ τ else none
      | none => none := rfl

/-- Replaying a concatenation replays the halves in turn. -/
theorem DImpl.replay_append (H : DImpl ι σ w) (st : σ) (τ₁ τ₂ : Transcript ι w) :
    H.replay st (τ₁ ++ τ₂) = (H.replay st τ₁).bind fun st₁ => H.replay st₁ τ₂ := by
  induction τ₁ generalizing st with
  | nil => rfl
  | cons q τ ih =>
    simp only [List.cons_append, DImpl.replay_cons]
    rcases H q.o q.arg st with _ | ⟨a, st₁⟩
    · rfl
    · dsimp only
      split
      · exact ih st₁
      · rfl

/-- Replaying a concatenation, as a relation on hidden states. -/
theorem DImpl.replay_append_eq_some (H : DImpl ι σ w) {st st₂ : σ} {τ₁ τ₂ : Transcript ι w} :
    H.replay st (τ₁ ++ τ₂) = some st₂ ↔
      ∃ st₁, H.replay st τ₁ = some st₁ ∧ H.replay st₁ τ₂ = some st₂ := by
  rw [DImpl.replay_append, Option.bind_eq_some_iff]

/-- Replaying one call: the implementation must give exactly the recorded answer. -/
theorem DImpl.replay_singleton (H : DImpl ι σ w) (st st' : σ) (q : Query ι w) :
    H.replay st [q] = some st' ↔ H q.o q.arg st = some (q.ans, st') := by
  rw [DImpl.replay_cons]
  rcases hH : H q.o q.arg st with _ | ⟨a, st₁⟩
  · simp
  · dsimp only
    by_cases ha : a = q.ans
    · subst ha; simp
    · simp [ha]

/-- Replaying along a restriction is replaying the renamed transcript. -/
theorem DImpl.replay_comap (H : DImpl κ σ w) (e : ι → κ) (st : σ) (τ : Transcript ι w) :
    (H.comap e).replay st τ = H.replay st (τ.map (Query.map e)) := by
  induction τ generalizing st with
  | nil => rfl
  | cons q τ ih =>
    simp only [List.map_cons, DImpl.replay_cons, DImpl.comap, Query.map_o, Query.map_arg,
      Query.map_ans]
    rcases H (e q.o) q.arg st with _ | ⟨a, st₁⟩
    · rfl
    · dsimp only
      by_cases ha : a = q.ans <;> simp [ha, ih]

/-- The aborting implementation replays exactly the empty transcript. -/
@[simp] theorem DImpl.replay_abort (st st' : Unit) (τ : Transcript ι w) :
    (DImpl.abort : DImpl ι Unit w).replay st τ = some st' ↔ τ = [] := by
  cases τ with
  | nil => simp
  | cons q τ => simp [DImpl.replay_cons, DImpl.abort]

end replay

/-! ## Reference interpreter

Executable semantics, agreeing with `Exec`. `run S C H fuel c s st` executes `c` from
machine state `s` against the deterministic implementation `H` started in hidden state
`st`, and returns the final machine state, the final hidden state, the transcript, and
the time, net and peak memory. `fuel` bounds the recursion depth (every recursive call
consumes one unit, so any `fuel ≥` statement depth × loop trip counts suffices); `none`
means "ran out of fuel", a fault (an ill-shaped call, an out-of-range buffer access, a
`memPush` without capacity), or an oracle abort. The query arm checks the arity discipline
exactly as `Exec.query` does. Fuel is an interpreter artifact; no cost is derived from
it. -/

/-- The result of a run: final machine state, final hidden state, transcript, time, net
and peak memory change. -/
abbrev RunResult (ι σ : Type) (w : ℕ) := State w × σ × Transcript ι w × ℕ × ℤ × ℤ

/-- The reference interpreter. -/
def run {σ : Type} (S : OSpec ι) (C : CostModel) (H : DImpl ι σ w) :
    ℕ → Stmt ι w → State w → σ → Option (RunResult ι σ w)
  | 0, _, _, _ => none
  | f + 1, c, s, st =>
    match c with
    | .skip => some (s, st, [], 0, 0, 0)
    | .seq c₁ c₂ => do
        let (s₁, st₁, τ₁, t₁, d₁, p₁) ← run S C H f c₁ s st
        let (s₂, st₂, τ₂, t₂, d₂, p₂) ← run S C H f c₂ s₁ st₁
        some (s₂, st₂, τ₁ ++ τ₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂))
    | .imm d v => some (s.setReg d v, st, [], C.imm, 0, 0)
    | .query o dsts args =>
        if args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup then
          match H o (args.map s.regs) st with
          | some (a, st') =>
            if a.length = S.cod o then
              some (s.setRegs dsts a, st', [(⟨o, args.map s.regs, a⟩ : Query ι w)],
                1, (0 : ℤ), (0 : ℤ))
            else none
          | none => none
        else none
    | .mov d a => some (s.setReg d (s.regs a), st, [], C.mov, 0, 0)
    | .un op d a => some (s.setReg d (op.eval (s.regs a)), st, [], C.un op, 0, 0)
    | .bin op d a b =>
        some (s.setReg d (op.eval (s.regs a) (s.regs b)), st, [], C.bin op, 0, 0)
    | .memAlloc b n =>
        some (s.allocBuf b (s.regs n).toNat, st, [],
          C.memAlloc + (s.regs n).toNat * C.allocPerWord,
          ((s.regs n).toNat : ℤ) - (s.caps b : ℤ),
          max (((s.regs n).toNat : ℤ) - (s.caps b : ℤ)) 0)
    | .memAllocI b n =>
        some (s.allocBuf b n, st, [], C.memAlloc + n * C.allocPerWord,
          (n : ℤ) - (s.caps b : ℤ), max ((n : ℤ) - (s.caps b : ℤ)) 0)
    | .memFree b => some (s.allocBuf b 0, st, [], C.memFree, -(s.caps b : ℤ), 0)
    | .memLen d b =>
        some (s.setReg d (BitVec.ofNat w (s.bufs b).size), st, [], C.memLen, 0, 0)
    | .memLoad d b i =>
        if h : (s.regs i).toNat < (s.bufs b).size then
          some (s.setReg d (s.bufs b)[(s.regs i).toNat], st, [], C.memLoad, 0, 0)
        else none
    | .memStore b i src =>
        if h : (s.regs i).toNat < (s.bufs b).size then
          some (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) h), st, [],
            C.memStore, 0, 0)
        else none
    | .memPush b src =>
        if (s.bufs b).size < s.caps b then
          some (s.setBuf b ((s.bufs b).push (s.regs src)), st, [], C.memPush, 0, 0)
        else none
    | .memPop b => some (s.setBuf b (s.bufs b).pop, st, [], C.memPop, 0, 0)
    | .ifNZ c thn els =>
        if s.regs c = 0 then do
          let (s', st', τ, t, d, p) ← run S C H f els s st
          some (s', st', τ, C.branch + t, d, p)
        else do
          let (s', st', τ, t, d, p) ← run S C H f thn s st
          some (s', st', τ, C.branch + t, d, p)
    | .whileNZ g cc b => do
        let (s₁, st₁, τg, tg, dg, pg) ← run S C H f g s st
        if s₁.regs cc = 0 then
          some (s₁, st₁, τg, tg + C.branch, dg, pg)
        else do
          let (s₂, st₂, τb, tb, db, pb) ← run S C H f b s₁ st₁
          let (s₃, st₃, τl, tl, dl, pl) ← run S C H f (.whileNZ g cc b) s₂ st₂
          some (s₃, st₃, τg ++ τb ++ τl, tg + C.branch + tb + tl, dg + db + dl,
            max pg (dg + max pb (db + pl)))

section interp

variable {σ : Type} {H : DImpl ι σ w}

@[simp] theorem run_zero (c : Stmt ι w) (s : State w) (st : σ) :
    run S C H 0 c s st = none := rfl

/-- The query arm, spelled out: the three call-site checks, the call, the answer-length
check. -/
theorem run_query (f : ℕ) (o : ι) (dsts args : List Reg) (s : State w) (st : σ) :
    run S C H (f + 1) (.query o dsts args) s st =
      if args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup then
        match H o (args.map s.regs) st with
        | some (a, st') =>
          if a.length = S.cod o then
            some (s.setRegs dsts a, st', [(⟨o, args.map s.regs, a⟩ : Query ι w)],
              1, (0 : ℤ), (0 : ℤ))
          else none
        | none => none
      else none := rfl

/-- **Interpreter soundness**: anything the interpreter computes is a real execution, with
exactly the costs and the transcript it reports, and replaying that transcript against `H`
reproduces the final hidden state. So `#eval`-ing a program gives numbers that the
`Exec`-level theorems are about. -/
theorem run_sound : ∀ (f : ℕ) {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ},
    run S C H f c s st = some (s', st', τ, t, d, p) →
      Exec S C c s τ s' t d p ∧ H.replay st τ = some st' := by
  intro f
  induction f with
  | zero => intro c s s' st st' τ t d p h; cases h
  | succ f ih =>
    intro c s s' st st' τ t d p h
    match c with
    | .skip =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.skip, rfl⟩
    | .seq c₁ c₂ =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, h⟩ := h
      simp only at h
      obtain ⟨⟨s₂, st₂, τ₂, t₂, d₂, p₂⟩, h₂, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨e₁, r₁⟩ := ih h₁
      obtain ⟨e₂, r₂⟩ := ih h₂
      exact ⟨.seq e₁ e₂, by rw [DImpl.replay_append, r₁, Option.bind_some, r₂]⟩
    | .imm d v =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.imm, rfl⟩
    | .query o dsts args =>
      rw [run_query] at h
      split at h
      · rename_i hc
        obtain ⟨ha, hd, hn⟩ := hc
        split at h
        · rename_i a st₁ hH
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
            refine ⟨.query ha hd hn hl, ?_⟩
            simp [DImpl.replay_cons, hH]
          · cases h
        · cases h
      · cases h
    | .mov d a =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.mov, rfl⟩
    | .un op d a =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.un, rfl⟩
    | .bin op d a b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.bin, rfl⟩
    | .memAlloc b n =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memAlloc, rfl⟩
    | .memAllocI b n =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memAllocI, rfl⟩
    | .memFree b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memFree, rfl⟩
    | .memLen d b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memLen, rfl⟩
    | .memLoad d b i =>
      simp only [run] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.memLoad ‹_›, rfl⟩
      · cases h
    | .memStore b i src =>
      simp only [run] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.memStore ‹_›, rfl⟩
      · cases h
    | .memPush b src =>
      simp only [run] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.memPush ‹_›, rfl⟩
      · cases h
    | .memPop b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memPop, rfl⟩
    | .ifNZ r thn els =>
      simp only [run] at h
      split at h <;> rename_i hc
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, h⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨e₁, r₁⟩ := ih h₁
        exact ⟨.ifNZ_false hc e₁, r₁⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, h⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨e₁, r₁⟩ := ih h₁
        exact ⟨.ifNZ_true hc e₁, r₁⟩
    | .whileNZ g r b =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s₁, st₁, τg, tg, dg, pg⟩, hg, h⟩ := h
      obtain ⟨eg, rg⟩ := ih hg
      dsimp only at h
      split at h <;> rename_i hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.while_done eg hc, rg⟩
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨s₂, st₂, τb, tb, db, pb⟩, hb, h⟩ := h
        obtain ⟨⟨s₃, st₃, τl, tl, dl, pl⟩, hl, h⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨eb, rb⟩ := ih hb
        obtain ⟨el, rl⟩ := ih hl
        refine ⟨.while_step eg hc eb el, ?_⟩
        rw [DImpl.replay_append, DImpl.replay_append, rg, Option.bind_some, rb,
          Option.bind_some, rl]

/-- Increasing fuel cannot change or lose a successful interpreter result. -/
theorem run_mono {f g : ℕ} (hfg : f ≤ g) {c : Stmt ι w} {s : State w} {st : σ}
    {r : RunResult ι σ w} (h : run S C H f c s st = some r) :
    run S C H g c s st = some r := by
  induction f generalizing g c s st r with
  | zero => simp at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hfg' : f ≤ g := by omega
      cases c with
      | seq c₁ c₂ =>
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨r₁, h₁, r₂, h₂, hr⟩ := h
        exact ⟨r₁, ih hfg' h₁, r₂, ih hfg' h₂, hr⟩
      | ifNZ r thn els =>
        simp only [run] at h ⊢
        split at h <;> rename_i hc
        all_goals simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        all_goals obtain ⟨r', hr', heq⟩ := h; exact ⟨r', ih hfg' hr', heq⟩
      | whileNZ guard r body =>
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨rg, hg, h⟩ := h
        refine ⟨rg, ih hfg' hg, ?_⟩
        split at h <;> rename_i hc
        · simp only [hc, ↓reduceIte]; exact h
        · simp only [hc, ↓reduceIte]
          simp only [Option.bind_eq_some_iff] at h ⊢
          obtain ⟨rb, hb, rl, hl, heq⟩ := h
          exact ⟨rb, ih hfg' hb, rl, ih hfg' hl, heq⟩
      | _ => exact h

/-- Two results at different fuels agree. -/
theorem run_agree {f g : ℕ} {c : Stmt ι w} {s : State w} {st : σ} {r r' : RunResult ι σ w}
    (h : run S C H f c s st = some r) (h' : run S C H g c s st = some r') : r = r' := by
  have := run_mono (le_max_left f g) h
  rw [run_mono (le_max_right f g) h'] at this
  exact (Option.some.inj this).symm

/-- **Interpreter completeness**: every execution whose transcript `H` replays is found by
the interpreter with enough fuel. -/
theorem run_complete {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (he : Exec S C c s τ s' t d p) :
    ∀ {st st' : σ}, H.replay st τ = some st' →
      ∃ f, run S C H f c s st = some (s', st', τ, t, d, p) := by
  induction he with
  | skip => intro st st' hr; cases hr; exact ⟨1, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    intro st st' hr
    rw [DImpl.replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨st₁, hr₁, hr₂⟩ := hr
    obtain ⟨f₁, h₁⟩ := ih₁ hr₁
    obtain ⟨f₂, h₂⟩ := ih₂ hr₂
    refine ⟨max f₁ f₂ + 1, ?_⟩
    simp only [run, run_mono (le_max_left f₁ f₂) h₁, run_mono (le_max_right f₁ f₂) h₂,
      Option.bind_eq_bind, Option.bind_some]
  | @query o dsts args s ans ha hd hn hans =>
    intro st st' hr
    rw [DImpl.replay_cons] at hr
    refine ⟨1, ?_⟩
    rw [run_query, ite_eq_left_iff.mpr (fun h => absurd ⟨ha, hd, hn⟩ h)]
    rcases hH : H o (args.map s.regs) st with _ | ⟨a, st₁⟩
    · simp only [hH] at hr; cases hr
    · simp only [hH] at hr
      split at hr
      · rename_i haa
        subst haa
        simp only [DImpl.replay_nil, Option.some.injEq] at hr
        subst hr
        simp [hans]
      · cases hr
  | ifNZ_true hc _ ih =>
    intro st st' hr
    obtain ⟨f, h⟩ := ih hr
    refine ⟨f + 1, ?_⟩
    simp only [run, ite_eq_right hc, h, Option.bind_eq_bind, Option.bind_some]
  | ifNZ_false hc _ ih =>
    intro st st' hr
    obtain ⟨f, h⟩ := ih hr
    refine ⟨f + 1, ?_⟩
    simp only [run, hc, ↓reduceIte, h, Option.bind_eq_bind, Option.bind_some]
  | while_done _ hc ih =>
    intro st st' hr
    obtain ⟨f, h⟩ := ih hr
    refine ⟨f + 1, ?_⟩
    simp only [run, h, Option.bind_eq_bind, Option.bind_some, hc, ↓reduceIte]
  | while_step _ hc _ _ ihg ihb ihl =>
    intro st st' hr
    rw [DImpl.replay_append, DImpl.replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨st₂, hr₁₂, hr₃⟩ := hr
    rw [Option.bind_eq_some_iff] at hr₁₂
    obtain ⟨st₁, hr₁, hr₂⟩ := hr₁₂
    obtain ⟨fg, hg⟩ := ihg hr₁
    obtain ⟨fb, hb⟩ := ihb hr₂
    obtain ⟨fl, hl⟩ := ihl hr₃
    refine ⟨max fg (max fb fl) + 1, ?_⟩
    simp only [run, run_mono (by omega : fg ≤ max fg (max fb fl)) hg,
      run_mono (by omega : fb ≤ max fg (max fb fl)) hb,
      run_mono (by omega : fl ≤ max fg (max fb fl)) hl,
      Option.bind_eq_bind, Option.bind_some, ite_eq_right hc]
  | _ => intro st st' hr; cases hr; exact ⟨1, by simp [run, *]⟩

/-- With enough fuel the interpreter's result is fixed from then on. -/
theorem Exec.run_eventually {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (he : Exec S C c s τ s' t d p) {st st' : σ} (hr : H.replay st τ = some st') :
    ∃ n, ∀ f, n ≤ f → run S C H f c s st = some (s', st', τ, t, d, p) := by
  obtain ⟨n, hn⟩ := run_complete he hr
  exact ⟨n, fun _ hf => run_mono hf hn⟩

/-- A query-free execution is found by the interpreter against any implementation, with
the hidden state untouched. -/
theorem run_complete_nil {c : Stmt ι w} {s s' : State w} {t : ℕ} {d p : ℤ}
    (he : Exec S C c s [] s' t d p) (st : σ) :
    ∃ f, run S C H f c s st = some (s', st, [], t, d, p) :=
  run_complete he rfl

end interp

end Caliper
