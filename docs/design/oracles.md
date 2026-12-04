# Oracle Caliper: the synthesized design

## Decisions

This note is historical: it is the design of the `feat/oracles` prototype library `CaliperOracle`, kept for its rationale, and no longer describes the code.
Four owner decisions followed it and override it where they disagree:

- **D1. Every call costs exactly 1.** There is no per-port price table: no `OCost`, `OCost.comap`, `HonestFor` or `AdmissibleFor` (graft G3 is dropped), and `CostModel` has no entry for calls.
- **D2. Oracles are computationally magic.** What an implementation computes and the state it keeps are not accounted; oracle memory is not measured, so there is no `Impl.SizeBounded` and no footprint lemma (graft G13 is dropped).
- **D3. Adversaries are Caliper code.** Extractors, simulators and reductions are Caliper programs that run adversary code, answer its calls with their own code and rewind it; this is the linking layer of [the linking design](linking.md) (`Caliper/Link.lean`, `CaliperExamples/Rewind.lean`).
- **D4. One machine.** The oracle machine replaced the tape machine in the main library: `Caliper.Stmt ι w` with `query`, no `rand` instruction, no `tapePos`, no `CostModel.rand` and no tape measure. The prototype library and its adequacy layer (graft G9) are gone.

The current description is the user chapter [Oracles](../07-oracles.md).
The memory instructions quoted below (`memAlloc`, `memFree`, `memPush`, `memPop`) and the `caps` field of `State` are those of the time; the machine now has the length-only memory model, where `memResize`/`memResizeI` (a zero-filling realloc) are the only sizing instructions and a buffer's length is its only size ([Memory](../02-memory.md)).

Synthesis of the four panel designs (`A-world`, `B-kernel`, `C-effects`, `D-transcript`) and the three judgments (proof engineering, cryptographic use, machine-model soundness).
This document is the design of record for the `feat/oracles` prototype.


---

## 0. Decision in one page

**Base: D-transcript.** In D, a program is a deterministic strategy: `Exec` is indexed by a transcript and never mentions an oracle implementation. An implementation is an arbitrary stateful PMF-valued Lean function with hidden state. Every probabilistic notion is one countable `ENNReal` sum over finite transcripts.

The reason for choosing D: its sequencing law `wp_seq` is *exact*, it is proved with no measure theory, and it holds for every implementation. That covers the tape, the lazy RO, the ideal cipher, the GGM and a rewinding adversary, with no per-oracle obligation:
- no `Fresh` filtration, which was A's tax;
- no fuel limit or monotone-convergence diagonal argument, which was B's and C's tax;
- no `Countable σ`.

The Kraft bound, `frame_inl`, data refinement (`abstract`), the query rule, `ifNZ` and `of_triple` are already proved in D's sketch using only the standard axioms. Both the proof-engineering judge and the soundness judge put D's proved core first or second.

**Grafts.** Each graft fixes a flaw a judge found or fills a gap:

| # | Graft | From | Fixes |
|---|---|---|---|
| G1 | `Exec` is indexed by the interface `S : OSpec ι`. The query rule requires `args.length = S.dom o`, `dsts.length = S.cod o`, `dsts.Nodup` and `ans.length = S.cod o` | A (premises), B (answer-length check) | D's confirmed R4 loophole (`D-adv.lean`: a unit-cost hash of `n` words). The answer-length gap in A |
| G2 | Typed port index `ι` with `OSpec.sum`/`comap`, so `(S₁.sum S₂).comap Sum.inl = S₁` holds by `rfl`. No ℕ oracle names | A, C, D | B's name collision: tape and RO `hash` were both name 0 in B's own example (`B-adv.lean`) |
| G3 | Per-port price table `OCost.query : ι → ℕ`, default 1, `Admissible` ⇒ ≥ 1, with `OCost.comap` | A, B | D/C's single global price. Lets AES, a fixed-curve op, `advNext := t_A` and `save := |snapshot|` be priced honestly |
| G4 | Lens-based `Embed` (a SubOracle) generalizing `frame_inl` and `abstract`, composable (`trans`, `ofEmpty`), and indexed by an injective port map | B (`Embed`), D (`SubOracle` proposal) | Nested sums, joint worlds (an adversary sharing the RO), one `lift` call |
| G5 | Loop rule = Park induction on a finite potential, with `1 ≤ C.branch`. A.s. termination is *derived*, as in B's `whileNZ_ast` plan, on top of D's `wp` | B, A (`ProbTripleE`), C (ert) | D's "Park bounds only time", and D's constant-`q` geometric rule, which cannot express a state-dependent success probability ε(snapshot) |
| G6 | State-dependent pre-expectation triple `ProbTripleE` (T, G : `State → σ → ℝ≥0∞`) | A, B (`ProbTripleV`) | Extractors whose cost depends on the adversary or RO state |
| G7 | Transcript-observable `wpT` (observable may read τ) | D (proposal), cryptographic judge | Per-oracle query counts q_H, q_A; footprint bounds |
| G8 | `Option`-valued implementations: `none` = oracle abort, which is missing mass, like a fault | B | Non-lossless adversaries; an exhausted ideal cipher. C's "handlers must be total" |
| G9 | Adequacy-first, additive migration. Fixed-tape adequacy by induction, both directions; old deterministic code imported with `Triple.of_legacy`; then `ProbTriple.of_legacy` into an *exact* cursor-carrying tape | A (adequacy_fwd/bwd, of_legacy), B (fuel-exact fixed tape) | Existing results flow in before the measure-theoretic bridge is done |
| G10 | Implementations are pure PMF-valued functions. No generic monad inside the logic; `wp_withCostModel` is proved for *this* semantics | C (lesson), B (`den_withCostModel`) | C's false time-unobservability claim (it fails for `ContT`/`IO` handlers) |
| G11 | Convention: `ProbTriple` quantifies over the initial oracle state, so keys and functions are sampled through setup ports or lazily. Eager presentations get a separate initial-distribution judgment `ProbTripleInit μ₀` | A (eager-RO counterexample) | D's overclaim that `abstract` covers eager vs lazy RO. It does not; the corrected statement is in §9 |
| G12 | Relay pattern for adversary RO queries, plus a forkable lazy RO (`snap`/`restore` of the table) | cryptographic judge | Forking with fresh answers after the fork; no hand-built joint world |
| G13 | Oracle memory: `Impl.SizeBounded size growth` with a footprint lemma, plus lowering-contract rows (K_o instructions, M_o words) | A, B, D | Free-RAM oracles are *measurable*, not silently free |

**Not adopted:**
- A's world/`Fresh` architecture: R1 would need noncomputable derandomization (`KOracle.toWorld`), and every multi-oracle seq rule would rest on unproved `Fresh.sum`.
- B's fuel semantics and ℕ names.
- C's dual semantics (`runM` + `OExec`). Its `OExec` is missing constructors, so its `runM_sound_complete` is false as stated (`C-adv.lean`).

C's free-monad denotation and VCVio bridge are kept as an optional downstream layer (§12).

---

## 1. Interface, syntax, cost

```lean
namespace Caliper.Oracle
open Caliper (Reg BufId Word UnOp BinOp CostModel)

/-- An oracle interface: arities in words. `ι` is a *type parameter*, so interfaces over
    sum types compose definitionally. -/
structure OSpec (ι : Type) where
  dom : ι → ℕ
  cod : ι → ℕ

def OSpec.comap (S : OSpec κ) (e : ι → κ) : OSpec ι := ⟨S.dom ∘ e, S.cod ∘ e⟩
def OSpec.sum (S₁ : OSpec ι) (S₂ : OSpec κ) : OSpec (ι ⊕ κ) :=
  ⟨Sum.elim S₁.dom S₂.dom, Sum.elim S₁.cod S₂.cod⟩
def OSpec.empty : OSpec Empty := ⟨Empty.elim, Empty.elim⟩
example : (S₁.sum S₂).comap Sum.inl = S₁ := rfl
example : (S₁.sum S₂).comap Sum.inr = S₂ := rfl
def OSpec.MaxArity (S : OSpec ι) (K : ℕ) : Prop := ∀ o, S.dom o + S.cod o ≤ K

/-- Today's `Caliper.Stmt` with `rand` replaced by `query`. -/
inductive Stmt (ι : Type) (w : ℕ) where
  | skip | seq (c₁ c₂ : Stmt ι w) | imm (d : Reg) (v : Word w)
  | query (o : ι) (dsts args : List Reg)          -- dsts ← o(args)
  | mov (d a : Reg) | un (op : UnOp) (d a : Reg) | bin (op : BinOp) (d a b : Reg)
  | memAlloc (b : BufId) (n : Reg) | memAllocI (b : BufId) (n : ℕ) | memFree (b : BufId)
  | memLen (d : Reg) (b : BufId) | memLoad (d : Reg) (b : BufId) (i : Reg)
  | memStore (b : BufId) (i src : Reg) | memPush (b : BufId) (src : Reg) | memPop (b : BufId)
  | ifNZ (c : Reg) (thn els : Stmt ι w) | whileNZ (guard : Stmt ι w) (c : Reg) (body : Stmt ι w)
-- deriving Repr, BEq given instances on ι

def Stmt.mapO (e : ι → κ) : Stmt ι w → Stmt κ w            -- functor: mapO_id, mapO_comp
def Stmt.UsesOnly (p : ι → Prop) : Stmt ι w → Prop         -- Decidable for DecidablePred p
abbrev Stmt.QueryFree (c : Stmt ι w) : Prop := c.UsesOnly (fun _ => False)  -- = RandomFree
def Stmt.toEmpty : (c : Stmt ι w) → c.QueryFree → Stmt Empty w
theorem Stmt.mapO_toEmpty (h : c.QueryFree) : (c.toEmpty h).mapO Empty.elim = c
def Stmt.WellArity (S : OSpec ι) : Stmt ι w → Prop        -- every call site: lengths match, dsts.Nodup; Decidable
def Stmt.Writes : Stmt ι w → Reg → Prop                   -- | .query _ dsts _, r => r ∈ dsts
def Stmt.Touches : Stmt ι w → BufId → Prop                -- | .query .., _ => False
def Stmt.Straight / LoopFree / AllocFree / memBound         -- query is straight-line, alloc-free
def Stmt.staticTime (C : OCost ι) : Stmt ι w → ℕ           -- | .query o .. => C.query o

/-- The tape port. -/
inductive TapeOp | rand deriving DecidableEq, Repr
def tapeSpec : OSpec TapeOp := ⟨fun _ => 0, fun _ => 1⟩
class HasTape (ι : Type) where tape : ι                    -- generic library code, no mapO needed
abbrev Stmt.rand [HasTape ι] (d : Reg) : Stmt ι w := .query HasTape.tape [d] []

/-- Cost table: still indexed by the instruction only. -/
structure OCost (ι : Type) extends CostModel where
  query : ι → ℕ := fun _ => 1                              -- R4: one unit per call by default
structure OCost.Admissible (C : OCost ι) : Prop where
  base  : C.toCostModel.Admissible
  query : ∀ o, 1 ≤ C.query o
def OCost.comap (C : OCost κ) (e : ι → κ) : OCost ι := { C with query := C.query ∘ e }
def OCost.unit : OCost ι := {}
def OCost.ofCost (C : CostModel) : OCost TapeOp := { C with query := fun _ => C.rand }
/-- Calibration honesty for large ports: marshalling is paid for. -/
def OCost.HonestFor (C : OCost ι) (S : OSpec ι) (k : ℕ) : Prop := ∀ o, S.dom o + S.cod o ≤ k * C.query o
```

Notes:
- **Names are syntax.** Oracle ports are values of `ι` in the program text, exactly like registers and buffer names. `UsesOnly`, `WellArity`, `Writes` and `Touches` are decidable and structural. Liveness treats a query as reading `args` and writing `dsts`.
- `CostModel.rand` becomes vestigial inside `OCost` during the prototype, and is removed in Phase 2 (§11). The old price survives through `OCost.ofCost`.
- `OCost` is a separate table per port. A subroutine is normally proved for **every** `C` (Caliper's convention already), with a bound written in terms of `C.query o`. At the lift, `C.comap e` reprices it definitionally: `(C.comap Sum.inl).query o = C.query (.inl o)` by `rfl`.

---

## 2. Machine state, transcripts, `Exec`

```lean
/-- Today's `Caliper.State` minus `tapePos`. -/
structure State (w : ℕ) where
  regs : Reg → Word w
  bufs : BufId → Array (Word w)
  caps : BufId → ℕ
def State.setRegs : State w → List Reg → List (Word w) → State w

structure Query (ι : Type) (w : ℕ) where
  o : ι
  arg ans : List (Word w)
abbrev Transcript (ι : Type) (w : ℕ) := List (Query ι w)
abbrev Outcome (w : ℕ) := State w × ℕ × ℤ × ℤ          -- state, time, net, peak

inductive Exec (S : OSpec ι) (C : OCost ι) :
    Stmt ι w → State w → Transcript ι w → State w → ℕ → ℤ → ℤ → Prop where
  | query {o dsts args s ans}
      (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
      (hans : ans.length = S.cod o) :
      Exec S C (.query o dsts args) s [⟨o, args.map s.regs, ans⟩] (s.setRegs dsts ans) (C.query o) 0 0
  | seq : Exec S C c₁ s τ₁ s₁ t₁ d₁ p₁ → Exec S C c₂ s₁ τ₂ s₂ t₂ d₂ p₂ →
      Exec S C (c₁ ;; c₂) s (τ₁ ++ τ₂) s₂ (t₁ + t₂) (d₁ + d₂) (max p₁ (d₁ + p₂))
  | while_step : … → Exec S C (.whileNZ g c b) s (τg ++ τb ++ τl) s₃ (tg + C.branch + tb + tl) …
  -- every other rule is today's rule with transcript []
```

Where the oracle state lives: in the implementation's **hidden state** `σ` (§3), not in `State`.
- The tape cursor becomes the hidden state of the fixed-tape or cursor implementation, and disappears for the stateless sampler.
- The RO table, the GGM table and adversary snapshots are hidden states too.
- Specifications see hidden state through the second argument of their assertions (`P Q : State w → σ → Prop`). Programs see it only through answers.

Exec metatheory (from D, adapted to the spec index; all proved in D's sketch modulo the extra premises):

```lean
theorem Exec.deterministic   : Exec S C c s τ s₁ t₁ d₁ p₁ → Exec S C c s τ s₂ t₂ d₂ p₂ → s₁ = s₂ ∧ t₁ = t₂ ∧ d₁ = d₂ ∧ p₁ = p₂
theorem Exec.prefix_unique   : Exec S C c s τ₁ .. → Exec S C c s τ₂ .. → τ₁ ++ ρ₁ = τ₂ ++ ρ₂ → τ₁ = τ₂ ∧ …
theorem Exec.coherent        : Exec S C c s τ₁ r₁ → Exec S C c s τ₂ r₂ → Coh τ₁ r₁ τ₂ r₂
theorem Exec.transcript_nil_of_queryFree : c.QueryFree → Exec S C c s τ s' t d p → τ = []
theorem Exec.query_arity     : Exec S C c s τ s' t d p → ∀ q ∈ τ, q.arg.length = S.dom q.o ∧ q.ans.length = S.cod q.o
theorem Exec.mapO (e)        : Exec (S'.comap e) (C'.comap e) c s τ s' t d p → Exec S' C' (c.mapO e) s (τ.map (Query.map e)) s' t d p
theorem Exec.of_mapO (e)     : Exec S' C' (c.mapO e) s τ' s' t d p → ∃ τ, τ' = τ.map (Query.map e) ∧ Exec (S'.comap e) (C'.comap e) c s τ s' t d p
theorem Exec.peak_le_time / net_le_peak / straight_time_eq / time_le_staticTime_of_loopFree / frame_reg / frame_buf   -- ports
```

**Cost honesty (R4) as semantics, not advice (G1).**
- A call with the wrong number of argument registers, or a non-`Nodup` destination list, has *no derivation*. It faults like an out-of-range `memLoad`.
- An answer of the wrong length also has no derivation, so an implementation that returns one contributes missing mass (a fault). It cannot truncate silently or leave a stale register.
- Hence `query hash [d] (List.range n)` with `n ≠ k` cannot appear in any `ProbTriple`, which demands mass 1 on good outcomes. Under a fixed `S`, one call moves exactly `S.dom o + S.cod o` words, a constant of the interface.
- `WellArity S c` is the decidable static check that rules such faults out ahead of time.

---

## 3. Implementations and the probability layer

```lean
/-- R1: any Lean function, stateful and randomized. `none` = oracle abort. -/
abbrev Impl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → PMF (Option (List (Word w) × σ))
abbrev DImpl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → Option (List (Word w) × σ)   -- executable
noncomputable def DImpl.toImpl (H : DImpl ι σ w) : Impl ι σ w := fun o x st => PMF.pure (H o x st)
def Impl.comap (I : Impl κ σ w) (e : ι → κ) : Impl ι σ w := fun o => I (e o)
noncomputable def Impl.sum (I : Impl ι σ w) (J : Impl κ ρ w) : Impl (ι ⊕ κ) (σ × ρ) w
/-- Lossless and well-shaped on well-formed inputs. -/
def Impl.Lossless (S : OSpec ι) (I : Impl ι σ w) : Prop :=
  ∀ o x st, x.length = S.dom o → (∑' a st', I o x st (some (a, st')) * ind (a.length = S.cod o)) = 1

/-- Weight of a transcript, threading the hidden state. -/
noncomputable def trace (I : Impl ι σ w) : σ → Transcript ι w → σ → ℝ≥0∞
  | σ₀, [],     σ' => if σ' = σ₀ then 1 else 0
  | σ₀, q :: τ, σ' => ∑' σ₁, I q.o q.arg σ₀ (some (q.ans, σ₁)) * trace I σ₁ τ σ'
theorem trace_append : trace I σ₀ (τ₁ ++ τ₂) σ₂ = ∑' σ₁, trace I σ₀ τ₁ σ₁ * trace I σ₁ τ₂ σ₂

noncomputable def res (S) (C) (c : Stmt ι w) (s : State w) (τ : Transcript ι w) : Option (Outcome w)  -- the unique outcome
/-- The one functional. Terminating runs only; divergence and faults are missing mass. -/
noncomputable def wpT (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (c : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' τ, ∑' σ', trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => f τ r σ')
noncomputable abbrev wp S I C c s σ₀ (f : Outcome w → σ → ℝ≥0∞) := wpT S I C c s σ₀ (fun _ r σ' => f r σ')
```

Laws (D proved all of them except where marked; the `wpT` and `Option` generalizations are mechanical):

```lean
theorem wp_one_le_one : wp S I C c s σ₀ (fun _ _ => 1) ≤ 1                          -- Kraft
theorem wp_ind_compl_eq_zero : wp (ind G) = 1 → wp (ind ¬G) = 0
theorem wpT_seq : wpT S I C (c₁ ;; c₂) s σ₀ f =
  wpT S I C c₁ s σ₀ (fun τ₁ r₁ σ₁ => wpT S I C c₂ r₁.1 σ₁ (fun τ₂ r₂ σ₂ => f (τ₁ ++ τ₂) (seqOut r₁ r₂) σ₂))
theorem wp_ifNZ_true / wp_ifNZ_false / wp_query / wp_of_exec_nil / wp_add / wp_const_mul / wp_mono
theorem wp_while : wp (.whileNZ g r b) s σ₀ f = wp g s σ₀ (fun rg σ₁ => if rg.1.regs r = 0 then f (doneOut rg) σ₁
                     else wp b rg.1 σ₁ (fun rb σ₂ => wp (.whileNZ g r b) rb.1 σ₂ (fun rl σ₃ => f (stepOut rg rb rl) σ₃)))  -- new; proof as wp_seq
/-- Time is invisible to programs *and* oracles (G10). -/
theorem wp_withCostModel (C C' : OCost ι) (f : Transcript ι w → State w → ℤ → ℤ → σ → ℝ≥0∞) :
  wpT S I C c s σ₀ (fun τ r σ' => f τ r.1 r.2.2.1 r.2.2.2 σ') = wpT S I C' c s σ₀ (fun τ r σ' => f τ r.1 r.2.2.1 r.2.2.2 σ')
```

So there are three layers:
- relational in the answers (`Exec`);
- deterministic for a fixed transcript (`res`);
- distributional through the single number `trace I σ₀ τ σ'`.

No measurability, no countability of `σ`, and no universe-1 world type. The runtime law with an `∞` atom is recoverable by Kraft: mass `wp (ind (t = n))` at `n`, defect `1 − wp 1` at `∞`. That is `runTimePMF`.

---

## 4. Program logic

```lean
/-- Deterministic (query-free) triple: today's `Triple` over transcript []. -/
def Triple (S : OSpec ι) (C : OCost ι) (P : State w → Prop) (c : Stmt ι w) (Q : State w → Prop)
    (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s, P s → ∃ s' t d p, Exec S C c s [] s' t d p ∧ Q s' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M

/-- Triple against a deterministic stateful handler: today's fixed-tape `Triple C tape`. -/
def TripleD (S) (C) (H : DImpl ι σ w) (P : State w → σ → Prop) (c) (Q : State w → σ → Prop) (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s st, P s st → ∃ τ s' st' t d p, Exec S C c s τ s' t d p ∧ trace H.toImpl st τ st' = 1 ∧
    Q s' st' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M

/-- Worst case over every adaptive answer strategy. Reductions run in T "whatever the oracle answers". -/
def UTriple (S) (C) (P : State w → Prop) (c) (Q : State w → Prop) (T : ℕ) (D M : ℤ) : Prop :=
  ∀ (ρ : Type) (H : DImpl ι ρ w), H.toImpl.Lossless S → ∀ st, TripleD S C H (fun s _ => P s) c (fun s _ => Q s) T D M

/-- Almost-sure safe termination + post + memory, and expected time ≤ T. No conditioning. -/
def ProbTriple (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (P : State w → σ → Prop) (c : Stmt ι w)
    (Q : State w → σ → Prop) (T : ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r _ => r.2.1) ≤ T

/-- ert-style: state-dependent pre-expectation T, post-expectation G (G6). -/
def ProbTripleE (S) (I : Impl ι σ w) (C) (P : State w → σ → Prop) (c) (Q : State w → σ → Prop)
    (T G : State w → σ → ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r σ' => r.2.1 + G r.1 σ') ≤ T s σ₀
theorem ProbTripleE.iff_probTriple : ProbTripleE S I C P c Q (fun _ _ => T) 0 D M ↔ ProbTriple S I C P c Q T D M
```

### 4.1 Key rules (exact statements)

```lean
-- Sequencing (proved in D; unchanged shape). No fresh-tail independence, any implementation.
theorem ProbTriple.seq (h₁ : ProbTriple S I C P c₁ R T₁ D₁ M₁) (h₂ : ProbTriple S I C R c₂ Q T₂ D₂ M₂) :
    ProbTriple S I C P (c₁ ;; c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂))
theorem ProbTripleE.seq (h₁ : ProbTripleE S I C P c₁ R T₁ T₂ D₁ M₁) (h₂ : ProbTripleE S I C R c₂ Q T₂ G D₂ M₂) :
    ProbTripleE S I C P (c₁ ;; c₂) Q T₁ G (D₁ + D₂) (max M₁ (D₁ + M₂))

-- Branching (proved in D)
theorem ProbTriple.ifNZ
    (ht : ProbTriple S I C (fun s st => P s st ∧ s.regs r ≠ 0) a Q T D M)
    (he : ProbTriple S I C (fun s st => P s st ∧ s.regs r = 0) b Q T D M) :
    ProbTriple S I C P (.ifNZ r a b) Q (C.branch + T) D M

-- One query (proved in D, plus arity premises)
theorem ProbTriple.query (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (hloss : ∀ s st, P s st → ∑' a st', I o (args.map s.regs) st (some (a, st')) * ind (a.length = S.cod o) = 1)
    (hQ : ∀ s st, P s st → ∀ a st', I o (args.map s.regs) st (some (a, st')) ≠ 0 → a.length = S.cod o →
        Q (s.setRegs dsts a) st') :
    ProbTriple S I C P (.query o dsts args) Q (C.query o) 0 0

-- Consequence (proved in D)
theorem ProbTriple.conseq : (∀ s st, P' s st → P s st) → (∀ s st, Q s st → Q' s st) → T ≤ T' → D ≤ D' → M ≤ M' →
    ProbTriple S I C P c Q T D M → ProbTriple S I C P' c Q' T' D' M'

-- Loops (G5): Park induction on a finite potential; a.s. termination derived, not assumed.
theorem ProbTripleE.whileNZ (hbr : 1 ≤ C.branch)
    {Inv J : State w → σ → Prop} (V Vg Vb G : State w → σ → ℝ≥0∞)
    (hg : ProbTripleE S I C Inv g J Vg (fun s st => C.branch + if s.regs r = 0 then G s st else Vb s st) Dg Mg)
    (hb : ProbTripleE S I C (fun s st => J s st ∧ s.regs r ≠ 0) body Inv Vb V Db Mb)
    (hV : ∀ s st, Inv s st → Vg s st ≤ V s st)
    (hfin : ∀ s st, Inv s st → V s st ≠ ⊤)
    (hmem : Dg + Db ≤ 0) :
    ProbTripleE S I C Inv (.whileNZ g r body) (fun s st => J s st ∧ s.regs r = 0) V G Dg (max Mg (Dg + Mb))
theorem ProbTriple.whileNZ_measure …          -- surely decreasing variant (port of Triple.whileNZ_measure)
theorem ProbTriple.whileNZ_geom (hq : 0 < q) … : ProbTriple S I C Inv (.whileNZ g r body) Q (K / q) D M  -- corollary

-- Countable cases over transcript classes (corollary of the definition of wp)
theorem ProbTriple.of_countable_cases {α : Type} [Countable α]
    (E : State w → σ → α → Set (Transcript ι w)) (cost : α → ℕ)
    (hd : ∀ s σ₀, Pairwise (Disjoint on E s σ₀))
    (hmass : ∀ s σ₀, P s σ₀ → ∑' a, wpT S I C c s σ₀ (fun τ _ _ => ind (τ ∈ E s σ₀ a)) = 1)
    (hgood : ∀ s σ₀, P s σ₀ → ∀ a τ r σ', τ ∈ E s σ₀ a → res S C c s τ = some r → trace I σ₀ τ σ' ≠ 0 →
        Q r.1 σ' ∧ r.2.1 ≤ cost a ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)
    (htime : ∀ s σ₀, P s σ₀ → ∑' a, wpT S I C c s σ₀ (fun τ _ _ => ind (τ ∈ E s σ₀ a)) * cost a ≤ T) :
    ProbTriple S I C P c Q T D M

-- of_deterministic reuse (of_randomFree analogue)
theorem ProbTriple.of_triple (h : Triple S C P c Q T D M) (R : σ → Prop) :
    ProbTriple S I C (fun s st => P s ∧ R st) c (fun s st => Q s ∧ R st) T D M          -- proved in D
theorem ProbTriple.of_tripleD (h : TripleD S C H P c Q T D M) : ProbTriple S H.toImpl C P c Q T D M
theorem ProbTriple.of_uniform (hC : C.Admissible) (h : UTriple S C P c Q T D M) (hI : I.Lossless S) :
    ProbTriple S I C (fun s _ => P s) c (fun s _ => Q s) T D M
```

**Soundness notes for the loop rule.**
- *Why `1 ≤ C.branch` matters.* Every completed iteration costs at least `C.branch ≥ 1`, so `Pr[≥ k iterations] · k ≤ V < ⊤`. The guard and body terminate a.s. by their own triples, so `1 − wp 1 ≤ Pr[∞ iterations] = 0`.
- *Proof plan (B's `whileNZ_ast` plan, transplanted).* Use `wp_while` plus `n`-iteration approximants: the `wp` of a loop is the supremum of its truncations, because each terminating transcript's derivation has finitely many iterations.
- *Memory.* `Dg + Db ≤ 0` gives net `≤ Dg` and peak `≤ max Mg (Dg + Mb)`.
- *retryZero.* It becomes a constant potential `V = 2^w (C.query .rand + C.branch)`, about 30 lines.
- *Extractors.* The potential may depend on the hidden state, e.g. `V st = K / ε(st.snapshot)`. This is what Goldreich–Kahan or forking-style rewind-until-success bounds need; the constant-`q` rule cannot express it.

---

## 5. Lifting and transfer (R5)

```lean
/-- A sub-oracle view: injective port map, matching interface, state lens, step law. -/
structure Embed (S : OSpec ι) (I : Impl ι σ w) (S' : OSpec κ) (J : Impl κ ρ w) where
  e       : ι → κ
  inj     : Function.Injective e
  spec    : S'.comap e = S                                   -- rfl for sums
  get     : ρ → σ
  put     : ρ → σ → ρ
  get_put : ∀ st a, get (put st a) = a
  put_get : ∀ st, put st (get st) = st
  put_put : ∀ st a b, put (put st a) b = put st b
  step    : ∀ o x st, J (e o) x st = (I o x (get st)).map (Option.map fun p => (p.1, put st p.2))

/-- `st` agrees with `st₀` outside the view. -/
def Embed.Frame (E : Embed S I S' J) (st₀ st : ρ) : Prop := E.put st (E.get st₀) = st₀

def Embed.refl : Embed S I S I
def Embed.inl (I) (J) : Embed S₁ I (S₁.sum S₂) (I.sum J)          -- e := Sum.inl, get := Prod.fst
def Embed.inr (I) (J) : Embed S₂ J (S₁.sum S₂) (I.sum J)
def Embed.trans : Embed S₁ I₁ S₂ I₂ → Embed S₂ I₂ S₃ I₃ → Embed S₁ I₁ S₃ I₃
def Embed.ofEmpty (J : Impl κ ρ w) : Embed OSpec.empty (fun o => o.elim : Impl Empty Unit w) S' J

theorem Embed.trace_map (E : Embed S I S' J) :
  trace J st (τ.map (Query.map E.e)) st' = ∑' a', trace I (E.get st) τ a' * ind (st' = E.put st a')
theorem wp_embed (E : Embed S I S' J) :
  wpT S' J C' (c.mapO E.e) s st f = wpT S I (C'.comap E.e) c s (E.get st) (fun τ r a' => f (τ.map (Query.map E.e)) r (E.put st a'))

-- THE transfer theorem: same T, D, M; pre/post read through the lens; the rest of the oracle state framed.
theorem ProbTriple.lift (E : Embed S I S' J) {R : ρ → Prop} (hR : ∀ st a, R st → R (E.put st a))
    (h : ProbTriple S I (C'.comap E.e) P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st) ∧ R st) (c.mapO E.e) (fun s st => Q s (E.get st) ∧ R st) T D M
theorem ProbTriple.lift_frame (E) (st₀ : ρ) (h : ProbTriple S I (C'.comap E.e) P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st) ∧ E.Frame st₀ st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ E.Frame st₀ st) T D M
theorem ProbTripleE.lift …                                         -- same, T and G read through get
theorem Triple.lift (hS : S'.comap e = S) (h : Triple S (C'.comap e) P c Q T D M) : Triple S' C' P (c.mapO e) Q T D M
theorem TripleD.lift (E : Embed S H.toImpl S' H'.toImpl) …
-- Special cases already proved in D: ProbTriple.frame_inl (= lift (Embed.inl I J)), ProbTriple.mapO_iff.

/-- Changing implementation, exactly-equivalent case (data refinement). Proved in D. -/
theorem ProbTriple.abstract (π : ρ → σ)
    (hπ : ∀ o x st, (I' o x st).map (Option.map fun p => (p.1, π p.2)) = I o x (π st))
    (h : ProbTriple S I C P c Q T D M) :
    ProbTriple S I' C (fun s st => P s (π st)) c (fun s st => Q s (π st)) T D M
```

How each R5 scenario reads:
1. **A subroutine over a subset of oracles.** Prove `c : Stmt ι w` once against `(S, I)`, for all `C`. In the game, use `c.mapO e` with `Embed` into the game world, then `ProbTriple.lift`.
   - For a sum world this is `Embed.inl`, one term, and the frame says the other oracles' state is untouched.
   - For nested worlds, compose with `Embed.trans`.
   - For joint worlds (an adversary sharing the RO state), give a lens onto the RO component. The step law holds for the RO ports, so the same theorem applies.
2. **No oracles.** Use `c : Stmt Empty w` (or `toEmpty` of a `QueryFree` program) with `Embed.ofEmpty`, or `ProbTriple.of_triple` directly. Legacy deterministic Caliper code enters through `Triple.of_legacy` (§8).
3. **Tape only, inside an RO game.** This is case 1 with `I = uniformImpl` and `J = lazyRO k`.
4. **A changed implementation.**
   - *Exactly equivalent* (counting sampler, cursor vs no cursor): use `abstract`.
   - *Genuinely different* (real hash vs RO): prove the subroutine parametrically, as `∀ σ (I : Impl ι σ w), I.Lossless S → Contract I → ProbTriple S I C …`, using only the generic rules, then instantiate. Answer-independent time bounds come for free via `UTriple` and `of_uniform`.
   - *Distributional claims across different implementations* are game hops, which belong to a relational layer that is out of scope (§12).
5. **Generic library code.** Code written against `[HasTape ι]` needs no `mapO` at all. Its proof is stated for any `(S, I)` with an `Embed tapeSpec uniformImpl S I` whose `e = fun _ => HasTape.tape`.

---

## 6. Interpreter (R6)

```lean
def run (S : OSpec ι) (C : OCost ι) (H : DImpl ι σ w) :
    ℕ → Stmt ι w → State w → σ → Option (State w × σ × Transcript ι w × ℕ × ℤ × ℤ)
theorem run_sound    : run S C H f c s st = some (s', st', τ, t, d, p) → Exec S C c s τ s' t d p ∧ trace H.toImpl st τ st' = 1
theorem run_complete : Exec S C c s τ s' t d p → trace H.toImpl st τ st' ≠ 0 → ∃ f, run S C H f c s st = some (s', st', τ, t, d, p)
theorem run_mono     : f ≤ g → run S C H f c s st = some r → run S C H g c s st = some r
```

- It is fuel-based and executable, and its query arm checks arities exactly like `Exec`.
- It records the transcript. Because `Exec` is implementation-free, a recorded transcript certifies the run under *any* implementation able to produce it. That makes it a replay certificate for differential testing of lowered oracles.
- Randomized implementations run through a seeded `DImpl` (a coin tape in the state). An optional `runM [Monad m]` over `StateT σ IO` is a testing convenience *outside* the logic (G10).

---

## 7. Cost rule (R4) and memory

**The rule.** `query o dsts args` costs `C.query o`, default 1 and at least 1 under `Admissible`. It has net and peak memory change 0. The table entry is indexed by the port, which is syntax, and never by the machine state, the oracle state, the answer or the implementation.

**Consequences:**
- `straight_time_eq` and `staticTime?` treat a query as straight-line, with static time `C.query o`.
- `peak_le_time` and `net_le_peak` carry over.
- `Exec.withCostModel` preserves the transcript.
- `wp_withCostModel` shows that neither programs nor implementations can observe elapsed time. An implementation's signature takes no time and no `C`, and the logic never runs implementations in an effectful monad.

**What stops smuggling:**
1. *Per-call I/O is fixed by the interface* (G1). There are no buffer arguments. Hashing `n` words takes about `n/k` calls to a fixed-arity compression or absorb port, plus the loads, each priced. Large calibrated ports satisfy `OCost.HonestFor S k`: `dom + cod ≤ k · C.query o`.
2. *Internal work is a declared assumption, classified per port:*
   - **Ideal.** RO, ideal cipher, GGM, black-box adversary. The call count *is* the measure; no lowering exists.
   - **Calibrated.** An AES block, a fixed-curve op, the RNG. `C.query o := ⌈K_o / c⌉` from the lowering table, so today's contract `real ≤ c·t` holds verbatim.
   - **Substituted.** Caliper code inlined by the linking theorem (§12), where cost is counted for real.

   The classification is recorded per port in the new docs page and in `docs/05-limitations.md` at Phase 2.
3. *Oracle-held memory is measurable rather than free* (G13):
   ```lean
   structure Impl.SizeBounded (I : Impl ι σ w) (size : σ → ℕ) (growth : ι → ℕ) : Prop where
     step : ∀ o x st a st', I o x st (some (a, st')) ≠ 0 → size st' ≤ size st + growth o
   theorem trace_size_le (h : I.SizeBounded size g) : trace I σ₀ τ σ' ≠ 0 → size σ' ≤ size σ₀ + (τ.map (g ∘ Query.o)).sum
   ```
   Together with `wpT` query counts, this bounds an RO table's or a snapshot store's footprint by `Σ_o growth o · E[#calls_o]`. "Pure-Caliper" memory claims require growth-0 ports.

   A combined memory judgment (program memory plus oracle footprint) is an open question (§13). Snapshot copies are priced through `C.query save`: set it to the snapshot size bound, which per-port pricing makes possible.
4. *Query counts.* `queries o τ := (τ.filter (·.o = o)).length` and `E[#calls_o] = wpT … (fun τ _ _ => queries o τ)`. `wpT_seq` composes them, which gives the q_H and q_A of birthday and programming-collision bounds.

**Lowering (new rows in the compilation contract).**
- `query o dsts args` lowers to marshalling `dom o` words into fixed ABI argument slots, a direct `call oracle_o` (ports are static, so there is no dynamic dispatch), and unmarshalling `cod o` words into `dsts`. That is `O(dom + cod)` instructions plus the body. `dsts.Nodup` makes the write-back unambiguous.
- Per lowerable oracle the row gives a constant `K_o` instructions and `M_o` words of persistent state: tape = RNG/CSPRNG buffer, AES-NI block, fixed-size hash block, fixed-group op.
- Ideal ports have no lowering. The RV64 backend reports "query to non-lowerable oracle unsupported", generalizing today's randomized-instruction error.

---

## 8. The tape as one instance; adequacy (R2)

```lean
noncomputable def uniformPMF (w) : PMF (Word w) := (Caliper.uniformWord w).toPMF
noncomputable def uniformImpl : Impl TapeOp Unit w := fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())
noncomputable def uniformCursor : Impl TapeOp ℕ w := fun _ _ n => (uniformPMF w).map fun v => some ([v], n + 1)
def tapeD (tape : Caliper.RandomTape w) : DImpl TapeOp ℕ w := fun _ _ pos => some ([tape pos], pos + 1)

def ofOld : Caliper.Stmt w → Stmt TapeOp w                 -- rand d ↦ .query .rand [d] []
def State.ofOld (s : Caliper.State w) : State w            -- forget tapePos
def State.toOld (s : State w) (pos : ℕ) : Caliper.State w
theorem trace_uniform : trace uniformImpl () τ () = if ∀ q ∈ τ, q.ans.length = 1 then (2^w)⁻¹ ^ τ.length else 0   -- proved in D
theorem uniformCursor_abstract : ProbTriple tapeSpec uniformImpl C (P ∘ ·) c … → ProbTriple tapeSpec uniformCursor C …  -- via abstract

-- Fixed tape, both directions (A's adequacy_fwd/bwd pattern; B's is fuel-exact):
theorem fixedTape_adequacy (C : CostModel) (tape) (c : Caliper.Stmt w) (s s' : Caliper.State w) (t d p) :
  Caliper.Exec C tape c s s' t d p ↔
  ∃ τ, Exec tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ (State.ofOld s') t d p ∧
       trace (tapeD tape).toImpl s.tapePos τ s'.tapePos = 1
theorem run_adequacy : (run tapeSpec (OCost.ofCost C) (tapeD tape) f (ofOld c) (State.ofOld s) s.tapePos).map proj
                      = (Caliper.run C tape f c s).map proj'                 -- old rfl examples survive
theorem Triple.of_legacy_tape (h : Caliper.Triple C tape P c Q T D M) :
  TripleD tapeSpec (OCost.ofCost C) (tapeD tape) (fun s n => P (s.toOld n)) (ofOld c) (fun s n => Q (s.toOld n)) T D M
/-- Legacy deterministic library code, usable in any oracle world. -/
def Stmt.legacy (c : Caliper.Stmt w) (hc : c.RandomFree) : Stmt κ w := ((ofOld c).toEmpty (by …)).mapO Empty.elim
theorem Triple.of_legacy (h : Caliper.Triple C tape P c Q T D M) (hc : c.RandomFree) (S : OSpec κ) (C' : OCost κ)
    (hC : C'.toCostModel = C) :
    Triple S C' (fun s => P (s.toOld 0)) (Stmt.legacy c hc) (fun s => Q (s.toOld 0)) T D M

-- Probabilistic tape (exact against the cursor-carrying sampler):
theorem uniform_adequacy (C) (c : Caliper.Stmt w) (s : Caliper.State w) (Q : Caliper.State w → ℕ → ℤ → ℤ → Prop) :
  Caliper.resultProb C c s Q =
  wp tapeSpec uniformCursor (OCost.ofCost C) (ofOld c) (State.ofOld s) s.tapePos
     (fun r n => ind (Q (r.1.toOld n) r.2.1 r.2.2.1 r.2.2.2))
theorem ProbTriple.of_legacy (h : Caliper.ProbTriple C P c Q T D M) :
  ProbTriple tapeSpec uniformCursor (OCost.ofCost C) (fun s n => P (s.toOld n)) (ofOld c) (fun s n => Q (s.toOld n)) T D M
theorem ProbTriple.to_legacy …                                 -- converse
```

Plan for `uniform_adequacy`, from D's §11 (1–2 days):
1. The old event is a disjoint union, over the terminating transcripts of `ofOld c`, of cylinders that fix `|τ|` words from the cursor. This uses `fixedTape_adequacy` and `Exec.withTape`; disjointness comes from `prefix_unique`.
2. Each cylinder's mass comes from `uniformTape_cylinder` shifted by `uniformTape_drop`, and equals `trace_uniform`.
3. Countable additivity over `Transcript TapeOp w`, which is countable.

`of_legacy` then generalizes this from indicators to observables using `runTimePMF_expect_eq`. This is the *only* place TapeMeasure.lean and Outcome.lean are still used.

---

## 9. Instance catalogue (R3)

| Oracle | Ports (dom → cod) | Hidden state σ | Implementation | Notes |
|---|---|---|---|---|
| **Uniform tape** | `rand : 0 → 1` | `Unit` | `uniformImpl` | `trace_uniform` proved. `uniformCursor` (σ = ℕ) is the exact adequacy target |
| Fixed tape | same | `ℕ` (old `tapePos`) | `tapeD tape : DImpl` | executable; `retryZero` replay by `decide` |
| **Lazy programmable RO** | `hash : k → 1`, `program : k+1 → 1` (flag) | `Table w := List (Word w) → Option (Word w)` | sample on miss and cache; `program` sets only a fresh point. Keys are `x.take k`, value `x[k]`; well-defined because `Exec` enforces arity | `lazyRO_consistent` proved in D. Adversary sees `hash` only (`UsesOnly`, or a sub-interface `Embed`); the simulator holds both |
| Forkable RO | `+ snap : 0 → 1`, `restore : 1 → 0` | `Table × List Table` | `restore` reinstates a saved table, so points queried after the snapshot are resampled | Forking semantics: same answers up to the fork, fresh after. Price `snap` by table size; footprint via `SizeBounded` |
| Real hash | RO interface | `Unit` | `realHash H : DImpl`; `program` fails (returns 0) | same interface, so parametric specs cover both |
| Eager RO | `hash : k → 1` | `(Fin k → Word w) → Word w` | Dirac lookup | Only meaningful with an initial distribution: `lazy_eager` below |
| **Concrete group** | `mul : 2m → m`, `inv : m → m` (an `m`-word encoding; 256-bit point at w = 64 ⇒ m = 4) | `Unit` | `pureD F` | Calibrated `C.query`. Honest alternative: implement the group in Caliper, prove a `Triple`, reuse via `of_triple` |
| **GGM (Maurer)** | `setup : 0 → 0` (samples secret x), `gen : 0 → 1`, `pk : 0 → 1`, `op : 2 → 1`, `inv : 1 → 1`, `eq : 2 → 1` | `Option (ZMod p) × List (ZMod p)` (handle table) | handles are indices; invalid handle ⇒ `none` (fault) | Adversary sees handles and equality bits only |
| GGM (Shoup) | `gen`, `op : 2ℓ → ℓ`, `inv` | `List (ZMod p × label)` | lazily sampled *injective* labels, uniform over unused labels | fixes D's with-collisions variant; arguments are about transcripts |
| **Keyed AES** | `keygen : 0 → 0`, `enc : 2 → 2` (128-bit block) | `Option Key` | key sampled by `keygen` into σ (G11); `enc` runs any verified Lean AES | calibrated price (AES-NI). `pureD` for a fixed public key |
| **Ideal cipher** | `enc`, `dec : 2 + 2 → 2` | per-key partial permutation table | lazily sampled, uniform over unused range; exhausted ⇒ `none` | two ports share one table |
| **Rewindable adversary** | `start : n → 0`, `next : a → b`, `save : 0 → 1`, `restore : 1 → 0` | `AdvState Γ` = current config + snapshot list (+ steps counter) | `advImpl (A : AdvModel Γ w)` with `step : Γ → List Word → PMF (Γ × List Word)` | coins live in Γ (drawn at `start`, or lazily by logical step index with a coin table in Γ), so `restore` replays the same coins |

**Adversaries and the RO: the relay pattern (G12).** The adversary model is RO-oblivious. Its `next` output is tagged as either an RO query `x` or a protocol message, and the extractor (a Caliper program) answers RO queries itself:
- by calling `hash`/`program` on its own RO port;
- or, after a rewind, by replaying logged answers from buffers it pays for and sampling fresh ones from the tape.

The game world is then a plain sum `advImpl A ⊕ lazyRO ⊕ tape`, and subroutines lift with `Embed.inl`/`trans`. An adversary that must call the RO directly instead gets a joint world `σ = σRO × AdvState`, where the adversary step is interpreted against the RO component (VCVio's `simulateQ`). `Embed`'s lens onto `σRO` still lifts simulator subroutines proved against `lazyRO` alone.

**Adversary pricing:**
- *Worst-case per step:* `C.query next := t_A`. The certified bound reads "own steps + t_A · #next", which is the standard reduction measure.
- *Expected-time adversary:* keep a `steps` counter in `AdvState`. The bound `E[t] + E[steps]` is a `wp` observable that includes the correlation rewinding introduces. Proving it needs a state-dependent potential (`ProbTripleE`) over the recorded coins.
- *`save`/`restore`:* priced per port by the snapshot size bound.
- *An adversary written as Caliper code:* needs a resumption semantics or linking (§12).

**Eager vs lazy, corrected (G11).** `ProbTriple` quantifies over *every* initial hidden state, so an eager oracle whose state *is* the sampled function gets worst-case semantics.
- The convention is to sample keys, secrets and functions through a setup port or lazily.
- The equivalence lives in the initial-distribution judgment:
  ```lean
  noncomputable def wpInit (μ₀ : PMF σ) … f := ∑' σ₀, μ₀ σ₀ * wp S I C c s σ₀ f
  def ProbTripleInit (S I C) (μ₀ : PMF σ) (P : State w → Prop) (c) (Q : State w → σ → Prop) (T) (D M) : Prop
  theorem lazy_eager (hc : c.UsesOnly (· = .hash)) (f : Outcome w → ℝ≥0∞) :
    wpInit (uniformFun) (eagerRO k) c s (fun r _ => f r) = wp (lazyRO k) c s (fun _ => none) (fun r _ => f r)
  ```
- `ProbTriple.abstract` does **not** cover eager vs lazy: its pointwise pushforward hypothesis fails (cryptographic judge). D's claim is withdrawn.

---

## 10. The worked example the prototype must contain (R5 end to end)

```lean
-- (1) A legacy deterministic Caliper routine from the main library, e.g. a word-mixing step:
--     h₀ : Caliper.Triple C RandomTape.zero Pmix mix Qmix Tmix 0 0, mix.RandomFree
-- (2) A tape-only subroutine proved once in the tape world:
def sample2 : Stmt TapeOp w := .query .rand [1] [] ;; .query .rand [2] [] ;; .bin .xor 3 1 2
theorem sample2_spec (C : OCost TapeOp) :
  ProbTriple tapeSpec uniformImpl C (fun _ _ => True) sample2 (fun _ _ => True) (2 * C.query .rand + C.bin .xor) 0 0
-- (3) The game over TapeOp ⊕ ROIdx: sample, mix (legacy), hash.
abbrev G := TapeOp ⊕ ROIdx
def game : Stmt G w := sample2.mapO .inl ;; Stmt.legacy mix hmix ;; .query (.inr .hash) [4] [3]
theorem game_spec (C : OCost G) :
  ProbTriple (tapeSpec.sum (roSpec 1)) (uniformImpl.sum lazyRO) C (fun _ _ => True) game
    (fun s st => st.2 [s.regs 3] = some (s.regs 4))
    (2 * C.query (.inl .rand) + C.bin .xor + Tmix + C.query (.inr .hash)) 0 0 :=
  ((sample2_spec _).lift (Embed.inl _ _) …).seq
    ((ProbTriple.of_triple (Triple.of_legacy h₀ hmix _ _ rfl) _).seq (lazyRO_consistent.lift (Embed.inr _ _) …))
-- (4) Parametric variant: the same proof for any lossless RO implementation (lazyRO or realHash).
```

The example exercises the query rule, `seq`, `lift` (both injections), `of_triple`, `Triple.of_legacy` and a postcondition that mentions the RO table.

---

## 11. Migration path for existing modules

**Phase 0: the prototype, additive only.** New library `CaliperOracle` (modules under `CaliperOracle/`, namespace `Caliper.Oracle`). It mirrors the existing `CaliperTest` layout: a three-line `lean_lib` entry in `lakefile.lean` and nothing else edited.

The alternative layout is modules under `Caliper/Oracle/` with one `import` line in `Caliper.lean`; that is an owner choice (§13). Either way, main-branch modules are untouched and keep building. Old and new are connected only by the adequacy theorems.

**Phase 1: the syntax switch, on the branch.**

| Module | Change |
|---|---|
| `Core.lean` | `Stmt w` becomes `Stmt ι w` with `query` replacing `rand`. Compatibility: `abbrev Caliper.Stmt w := Stmt TapeOp w` and an `@[match_pattern]` `Stmt.rand d := .query .rand [d] []`, so `cases`/`.rand` proofs parse. `State` loses `tapePos`. `Exec` becomes `Exec S C` with a transcript. The old fixed-tape judgment is a derived form: `ExecTape C tape c s s' := ∃ τ, Exec … ∧ trace (tapeD tape) …`. About 30 derivation inductions swap their `rand` arm for a `query` arm. `Writes`, `Touches`, `Straight`, `staticTime(?)`, `AllocFree`, `memBound` and the metatheory each gain one arm. |
| `Tape.lean` | `RandomFree` becomes `QueryFree`/`UsesOnly`. `withCostModel` now preserves the transcript. `tapePos_*` lemmas become `tapeD` state lemmas. `withTape` becomes "transcript-determined"; `run_complete`/`run_mono` are ported. |
| `Triple.lean` | Survives verbatim on query-free code (`Triple S C`), plus `TripleD`. Frame rules, `whileNZ_measure`, Time/SpaceTriple are ported mechanically. |
| `Liveness.lean`, `Render.lean`, `Builder.lean` | A query reads `args` and writes `dsts`. Render prints `d₁,…,dₙ ← o(a₁,…)` with `[ToString ι]`. Builder gets `Build ι w`, `Build.query S o args : Build ι w (List Reg)` (fresh dsts of length `S.cod o`) and `[HasTape ι]` for `rand`. |
| `W64.lean`, `Corpus`, `Examples.lean` | `Caliper64 := w = 64, ι := TapeOp` by default. Examples need port annotations in a few places. |

**Phase 2: the probability switch.**

| Module | Change |
|---|---|
| `ProbTriple.lean` | Replaced by `ProbTriple tapeSpec uniformCursor`. `seq` keeps the same statement; `of_randomFree` becomes `of_triple`; `rand` becomes an instance of `query`; `of_countable_cases` is restated over transcript classes. |
| `TapeMeasure.lean`, `Outcome.lean` | Kept, used only by `uniform_adequacy` (no longer imported by the logic). |
| `Probability.lean`, `PMF.lean`, `Geometric.lean` | Unchanged. `runTimePMF` gets a `wp` counterpart via Kraft. |
| `Retry.lean` | `retryZero` is re-proved with the Park rule (shorter), or transported by `of_legacy`. |
| `CaliperExamples/Composition.lean`, `CaliperExamples/Retry.lean` | Statements keep their numbers (5, 4, …). |
| `docs/` | New `07-oracles.md`. `04-compilation.md` gains the query row and the K_o/M_o oracle table. `05-limitations.md` gains the port-classification and oracle-memory paragraphs. `06-randomness.md` points at the tape instance. |
| CostModel | `rand` is removed; tape price is `C.query .rand`. |

---

## 12. Out of scope, or later, with designs

- **Linking / substitution** (absolute bounds for concrete oracles; charging a simulator for its RO table).
  - Syntax: `Stmt.link (h : κ → List Reg → List Reg → Stmt ι w) : Stmt (ι ⊕ κ) w → Stmt ι w`. This is C's `bindOp` with A's reserved-namespace calling convention; disjointness is decidable via `Writes`/`Touches`.
  - Time theorem, worst case: price hypothesis `T_o + dom o + cod o ≤ C.query o` (A). Memory picks up the implementation's buffers.
  - Expected case: tower property over `wpT_seq`.
  - Growing-state oracles (RO tables) need a state-dependent price, i.e. `ProbTripleE` with a potential, not a constant `C.query`.
  - Correctness is relational: the handler must implement `J` in distribution under a coupling of hidden state with buffers.
  - Estimate: about 2 weeks.
- **Relational / game-hop logic** (identical-until-bad, real hash vs RO). Out of scope, as in VCVio, SSProve and EasyCrypt. Transcript sums make identical-until-bad statable: `|wp I₁ f − wp I₂ f| ≤ wp I₁ (ind bad)` when traces agree off `bad`.
- **VCVio bridge** (optional downstream `CaliperVCV`, about 200 lines).
  - `denote : Stmt ι w → State w → OracleComp …` follows from D's strategy view: for terminating transcripts, the program is a finite tree.
  - The bridge needs a theorem that `evalDist (simulateQ impl (denote c s))` agrees with the `wp` law. VCVio's ROM, forking and birthday libraries then bound advantage, while Caliper bounds time, for the same program.
  - VCVio currently pins the same Mathlib (`fc4f59e`) and Lean v4.36, but its encoding is still moving. Mirror it; do not depend on it.
- **Caliper-coded adversaries** used as rewindable oracles need a small-step or resumption semantics. `Exec.coherent` already shows that a program *is* a strategy, but the conversion to `AdvModel` is not formalized.

---

## 13. Open questions for the owner

1. **Pricing.** Is a per-port table (default 1, calibratable) acceptable, or must every call be exactly one unit with calibration only via linking?
2. **Oracle memory.**
   - (a) Keep oracle-held state outside `D`/`M`, as with the tape today, with a documented limitation plus `SizeBounded` footprint lemmas.
   - (b) Add a combined memory judgment.
   - (c) Forbid non-zero-growth ports in "pure Caliper" claims.
3. **Initial oracle state.** Keep `ProbTriple`'s ∀-initial-state semantics, with setup ports for keys and functions as the convention, plus `ProbTripleInit μ₀` for eager presentations? Or make games carry an initial distribution by default?
4. **Adversary representation.** A Lean `AdvModel` (strategy with coins in its state), which is enough for extractor running-time bounds, or Caliper-code adversaries? The latter needs resumption semantics and linking.
5. **Expected-time adversaries under rewinding.** Is worst-case per-step pricing (`t_A`) enough, or do you need expected-time adversaries with the rewinding correlation handled?
6. **Prototype layout.** A separate `lean_lib CaliperOracle` (three lakefile lines), or `Caliper/Oracle/*` imported from `Caliper.lean`?
7. **End state.** Does Phase 1/2 eventually land on `main` (removing `State.tapePos` and `CostModel.rand`), or does the oracle layer stay a permanent sibling namespace connected by adequacy?
8. **Aborts.** Should oracle aborts (`none`) count as faults in the a.s. conjunct, which is the current proposal, or be a separate observable?
9. **VCVio.** In-house mirror plus optional bridge, or a direct dependency?
10. **Linking theorem priority.** Is it needed for the first security proofs (absolute bounds, charging simulators for RO tables), or are oracle-relative bounds enough initially?
11. **Universes.** Is `σ : Type` (universe 0) acceptable for adversary states (`ULift` otherwise)?
12. **Arity representation.** `List Reg` with semantic and decidable arity checks (proposed), or `Fin`-indexed register vectors in the syntax?

---

## 14. Prototype plan (`feat/oracles`, new modules only)

Layout: `CaliperOracle/*.lean` (namespace `Caliper.Oracle`), root `CaliperOracle.lean`, and a `lean_lib CaliperOracle` entry in `lakefile.lean`. No existing module is edited.

Starting material:
- Most of steps 2–5 and 8 are D's sketch, adapted in three mechanical ways: the `S` index with arity premises, `Option` answers, and the `wpT` observable.
- Step 7 copies the shape of A's `adequacy_fwd`/`adequacy_bwd`.
- Step 11 transplants B's `whileNZ_ast` plan.

Build with `lake build CaliperOracle -j 2` (sketches take about 4 GB RSS). Gate every critical theorem with `#print axioms` in a test file: only `propext`, `Classical.choice` and `Quot.sound`.

| # | Step | Files | Main definitions / theorems | Difficulty | Critical? |
|---|---|---|---|---|---|
| 0 | Scaffolding | `lakefile.lean` (3 lines), `CaliperOracle.lean` | library target, axiom-check test file | easy, 0.25 d | **critical** |
| 1 | Interface, syntax, costs | `CaliperOracle/Syntax.lean` | `OSpec`, `comap`/`sum`/`empty` (+ rfl lemmas), `Stmt ι w`, `mapO` (+ `mapO_id`, `mapO_comp`), `UsesOnly`/`QueryFree`/`WellArity` + `Decidable` instances, `toEmpty`, `Writes`/`Touches`/`Straight`/`staticTime`, `OCost`, `Admissible`, `comap`, `ofCost`, `HonestFor`, `TapeOp`/`tapeSpec`/`HasTape` | easy, 1 d | **critical** |
| 2 | Machine and `Exec` | `CaliperOracle/Exec.lean` | `State`, `setRegs`, `Query`, `Transcript`, spec-indexed `Exec` (G1), `deterministic`, `prefix_unique`, `coherent`, `withCostModel`, `transcript_nil_of_queryFree`, `query_arity`, `Exec.mapO`/`of_mapO`, `peak_le_time`, `straight_time_eq` | medium, 2–3 d (port from D plus premises) | **critical** |
| 3 | Implementations and weights | `CaliperOracle/Trace.lean` | `Impl` (Option), `DImpl`, `Lossless`, `trace`, `trace_append`, `lik`, `StratSet`, `kraft_bounded`, `Impl.sum`, `Impl.comap`, `trace_comap` | medium, 1.5 d (Kraft's inductive step sums over `some` answers) | **critical** |
| 4 | The functional | `CaliperOracle/WP.lean` | `res`, `ev`, `wpT`/`wp`, `wp_mono`/`add`/`const_mul`, `wp_one_le_one`, `wp_ind_compl_eq_zero`, `wpT_seq`, `wp_ifNZ_*`, `wp_query`, `wp_of_exec_nil`, `wp_withCostModel` | medium, 2 d | **critical** |
| 5 | Program logic | `CaliperOracle/Logic.lean` | `Triple`, `TripleD`, `ProbTriple`, `conseq`, **`seq`**, `ifNZ`, `query`, `of_triple`, `of_tripleD`; `ProbTripleE` + `seq` + `iff_probTriple` | easy–medium, 1.5 d (+0.5 d for E) | **critical** (d); `ProbTripleE` nice |
| 6 | Reference interpreter | `CaliperOracle/Interp.lean` | `run` (records transcript), `run_sound`, `run_mono`, `run_complete`; `decide`/`#guard` demos | medium, 2 d | **critical** (`run`, `run_sound`); `run_complete` nice |
| 7 | Tape instance and adequacy | `CaliperOracle/Tape.lean` | `uniformPMF`, `uniformImpl`, `uniformCursor`, `tapeD`, `trace_uniform`, `uniformCursor` ↔ `uniformImpl` via `abstract`, `ofOld`, `State.ofOld`/`toOld`, **`fixedTape_adequacy`** (both directions), `run_adequacy`, `Triple.of_legacy_tape`, `Stmt.legacy`, **`Triple.of_legacy`**; retryZero fixed-tape replay with the same numbers as `CaliperExamples/Retry.lean` | medium, 2–3 d | **critical** (a) |
| 8 | Lifting | `CaliperOracle/Lift.lean` | `Embed` (lens laws, step law, `spec`), `Frame`, `refl`/`inl`/`inr`/`trans`/`ofEmpty`, `Embed.trace_map`, `wp_embed`, **`ProbTriple.lift`**, `lift_frame`, **`Triple.lift`**, `TripleD.lift`, `frame_inl` as corollary, `ProbTriple.abstract`, `mapO_iff` | medium–hard, 3 d (`trace_map` by induction on τ using `put_put`/`get_put`; `inr`/`trans` lens bookkeeping) | **critical** (c) |
| 9 | Lazy programmable RO | `CaliperOracle/RO.lean` | `ROIdx`, `roSpec k`, `Table`, `lazyRO`, `realHash`, `lazyRO_lossless`, `lazyRO_consistent`, `lazyRO_program_consistent`, a seeded executable `lazyROD coins : DImpl` with a `decide` demo (a repeated hash consumes one coin) | easy–medium, 1.5 d | **critical** (b) |
| 10 | Worked R5 example | `CaliperOracle/Examples/ROReuse.lean` | `sample2_spec` (tape world); a legacy `RandomFree` routine from `Caliper.Examples` through `Triple.of_legacy`; `game_spec` over `TapeOp ⊕ ROIdx` (§10) with a post mentioning the RO table; a parametric variant instantiated to `lazyRO` and `realHash`; a tape-only spec reused under `Embed.trans` into `(Tape ⊕ RO) ⊕ Adv` | medium, 1.5 d | **critical** (e) |
| 11 | Loops | `CaliperOracle/Loop.lean` | `wp_while`, truncation lemma (wp of loop = ⨆ of n-iteration truncations), **`ProbTripleE.whileNZ`** (Park + derived a.s. termination), `ProbTriple.whileNZ_measure`, `whileNZ_geom`; `retryZero_spec'` and Composition's `retry_then_sample` re-proved | hard, 5–7 d | nice-to-have for the demo; **required for R7 parity** |
| 12 | Probabilistic tape adequacy | `CaliperOracle/TapeAdequacy.lean` | `uniform_adequacy`, **`ProbTriple.of_legacy`** (exact, `uniformCursor`), `to_legacy`; import `Caliper.retryZero_spec` unchanged | hard, 3–4 d (the one measure-theory bridge; reuses TapeMeasure/Outcome) | nice-to-have for the demo; **required for R2 completeness** |
| 13 | Further rules | `CaliperOracle/Rules.lean` | `of_countable_cases` (transcript classes), `UTriple` + `of_uniform` (needs `Admissible`: depth ≤ T, induction with losslessness), register frame `ProbTriple.frame_reg` | medium (1 d) + hard (3 d) | nice-to-have (high value for reductions) |
| 14 | Counting and memory | `CaliperOracle/Count.lean` | `queries o τ`, expected call counts via `wpT`, `Impl.SizeBounded`, `trace_size_le`, footprint corollary | easy–medium, 1.5 d | nice-to-have |
| 15 | More instances | `CaliperOracle/Instances/{Group,GGM,Cipher,Adversary,ForkRO,Eager}.lean` | `pureD`, `zmodGroup`, `ggmMaurer` (with setup), `ggmShoup`, `keyedAES`, `idealCipher` (Option abort), `advImpl` with relay tags and save/restore, `forkRO`, `eagerRO` + `wpInit`/`ProbTripleInit` + `lazy_eager` | medium per instance (0.5–1 d); `lazy_eager` hard (3 d) | nice-to-have; rewinding-extractor example using a state-dependent Park potential is the most valuable |
| 16 | Docs | `docs/07-oracles.md` (new file) | design summary, cost rule, port classification, lowering rows, limitations | easy, 0.5 d | nice-to-have |

**Estimates:**
- Critical path (steps 0–10): about 16–20 working days for one person, much of it porting already-proved sketch code.
- Steps 11–12, which reach parity with today's probabilistic library: another 8–11 days.
- Everything listed: about 7–8 person-weeks.
- Phase 1/2 migration of the existing library afterwards: about 2–3 weeks.

**Acceptance for the prototype** (steps 0–10, all sorry-free):
- (a) Tape is an instance: `fixedTape_adequacy`, `Triple.of_legacy`, and `uniformImpl` with `trace_uniform`.
- (b) The lazy RO is a stateful randomized oracle: `lazyRO`, with consistency and losslessness.
- (c) `ProbTriple.lift` and `Triple.lift` are proved.
- (d) `ProbTriple.seq` is proved.
- (e) `game_spec` is proved.

Steps 11–12 may land with honest, plan-documented sorries, listed in `CaliperOracle.lean`.
