# Oracles

[Documentation](00-overview.md)

This chapter describes the oracle prototype, the separate Lake library `CaliperOracle` (namespace `Caliper.Oracle`).
The `Caliper` library does not import it, and no module under `Caliper/` is edited: `lake build Caliper` never builds it.
Build it with `lake build CaliperOracle`.
Old and new machines are connected only by adequacy theorems.
The design of record is [the oracle design](design/oracles.md); this page describes what the Lean sources actually contain.

## Motivation

Caliper has exactly one source of input: `Stmt.rand d` reads the next word of an infinite uniform tape.
That suffices for randomized algorithms but not for cryptographic reductions, which run against a hash function modelled as a random oracle, a block cipher, a group, or an adversary.
Each of these is a black box with hidden state, and the running-time claim of interest is relative to it: the reduction's own steps plus a price per call.

The oracle machine generalizes `rand` to a call instruction against a typed interface.
The tape becomes one interface among many; its uniform sampler is one implementation.
Four goals shape the design:

- Implementations are arbitrary stateful randomized Lean functions, with no countability or measurability requirement on their state.
- A call is paid for: its price is a function of the port named in the program text, and the number of words it moves is fixed by the interface.
- A subroutine proved against a small oracle world is reused unchanged inside a bigger one.
- Every existing Caliper result about the tape carries over.

## Interfaces and the Query Instruction

An interface gives each port its argument and answer arity in words.
The port type `ι` is a type parameter, so interfaces over sum types compose definitionally.
These are excerpts from [Syntax.lean](../CaliperOracle/Syntax.lean):

```lean
structure OSpec (ι : Type) where
  dom : ι → ℕ
  cod : ι → ℕ

def OSpec.comap (S : OSpec κ) (e : ι → κ) : OSpec ι := ⟨S.dom ∘ e, S.cod ∘ e⟩

def OSpec.sum (S₁ : OSpec ι) (S₂ : OSpec κ) : OSpec (ι ⊕ κ) :=
  ⟨Sum.elim S₁.dom S₂.dom, Sum.elim S₁.cod S₂.cod⟩

theorem OSpec.sum_comap_inl (S₁ : OSpec ι) (S₂ : OSpec κ) :
    (S₁.sum S₂).comap Sum.inl = S₁ := rfl
```

`Stmt ι w` is Caliper's `Stmt w` with `rand` replaced by one constructor:

```lean
  | query (o : ι) (dsts args : List Reg)
```

`query o dsts args` sends the words in registers `args` to port `o` and writes the answer words into `dsts`.
Every other constructor has its Caliper meaning and price.
Ports are syntax, exactly like registers and buffer names, so `UsesOnly`, `WellArity`, `Writes` and `Touches` are structural and decidable.
A query reads `args`, writes `dsts`, and touches no buffer.
`Stmt.mapO e` renames ports along `e : ι → κ`; it is a functor (`Stmt.mapO_id`, `Stmt.mapO_comp`).
`Stmt.toEmpty` retypes query-free code to `Stmt Empty w`.

The tape is the one-port interface `rand : 0 → 1`:

```lean
inductive TapeOp where
  | rand
deriving DecidableEq, Repr, Inhabited

def tapeSpec : OSpec TapeOp := ⟨fun _ => 0, fun _ => 1⟩
```

Generic library code that draws words without being renamed uses the class `HasTape ι`, which designates a tape port, and the derived instruction:

```lean
abbrev Stmt.rand [HasTape ι] (d : Reg) : Stmt ι w := .query HasTape.tape [d] []
```

## Arity and Cost

### Arity is semantics

The query rule of `Exec` (below) has four premises: as many argument registers as `S.dom o`, as many destinations as `S.cod o`, no repeated destination, and an answer of length `S.cod o`.
A call violating any of them has no derivation: it faults, like an out-of-range `memLoad`.
An implementation returning an answer of the wrong length therefore produces a fault, not a silently truncated answer or a stale register.
Consequently one call to port `o` moves exactly `S.dom o + S.cod o` words (`Exec.query_arity`).

`Stmt.WellArity` is the decidable static check that rules these faults out ahead of time:

```lean
def Stmt.WellArity (S : OSpec ι) : Stmt ι w → Prop
  | .query o dsts args => args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b => a.WellArity S ∧ b.WellArity S
  | _ => True
```

`Exec.not_query_of_not_wellArity` states that an ill-shaped call site has no run at all.

### Per-port prices

The cost table is Caliper's `CostModel` plus one price per port, default one unit per call:

```lean
structure OCost (ι : Type) extends CostModel where
  query : ι → ℕ := fun _ => 1

structure OCost.Admissible (C : OCost ι) : Prop where
  base : C.toCostModel.Admissible
  query : ∀ o, 1 ≤ C.query o

def OCost.comap (C : OCost κ) (e : ι → κ) : OCost ι := { C with query := C.query ∘ e }
```

Like every other entry of the table, a port's price depends on the instruction only.
It never depends on the machine state, the oracle state, the answer or the implementation.
A call is memory-neutral: net and peak change are zero.
`OCost.unit` prices every entry and every port at one.
`OCost.ofCost C` turns an old table into a tape-port table in which a call costs what `rand` did.
The inherited `rand` field of `OCost` is vestigial: no instruction reads it.

Under `Admissible` every call costs at least one unit, so the running time bounds the number of calls (`Exec.length_le_time`), and every call's price is part of the running time (`Exec.price_le_time`).
Subroutines are proved for every table `C`, with the bound written in terms of `C.query o`.
At a lift (below) the table is restricted with `OCost.comap`, which reduces by `rfl`: `(C.comap Sum.inl).query o` is `C.query (.inl o)`.

The interfaces in the prototype and their price entries:

| Interface | Port | Arity (`dom → cod`) | Price | Source |
|---|---|---|---|---|
| `tapeSpec` | `rand` | `0 → 1` | `C.query .rand` | [Syntax.lean](../CaliperOracle/Syntax.lean) |
| `roSpec k` | `hash` | `k → 1` | `C.query .hash` | [RO.lean](../CaliperOracle/RO.lean) |
| `roSpec k` | `program` | `k + 1 → 1` | `C.query .program` | [RO.lean](../CaliperOracle/RO.lean) |
| `tapeSpec.sum (roSpec 1)` | `.inl .rand`, `.inr .hash`, `.inr .program` | as above | `C.query (.inl .rand)`, … | [ROReuse.lean](../CaliperOracle/Examples/ROReuse.lean) |
| `ctrSpec` (interpreter demo) | `()` | `0 → 1` | `C.query ()` | [Interp.lean](../CaliperOracle/Interp.lean) |

### Cost honesty for the words a call moves

`Admissible` is a condition per port.
It says nothing about how many words a call moves, so over an interface with unboundedly many ports of growing arity (a port family `n ↦ hash of n words`) it still admits unit prices.
The interface-level condition adds that each port's price pays for its traffic at a rate of `k` words per unit:

```lean
def OCost.HonestFor (C : OCost ι) (S : OSpec ι) (k : ℕ) : Prop :=
  ∀ o, S.dom o + S.cod o ≤ k * C.query o

structure OCost.AdmissibleFor (C : OCost ι) (S : OSpec ι) (k : ℕ) : Prop
    extends OCost.Admissible C where
  honest : C.HonestFor S k
```

Under `HonestFor S k` a run moves at most `k · time` words through the oracle interface (`Exec.words_le_time`), and in expectation at most `k · T` under a `ProbTriple` with time bound `T` (`ProbTriple.expected_words_le`).
Every admissible table is admissible for an interface of arity at most `K`, at rate `K` (`OCost.Admissible.admissibleFor`).
Over an interface without an arity bound, the unit table is honest at no rate (`OCost.not_honestFor_unit_of_unbounded`).
The RO interface has arity at most `k + 2` (`roSpec_maxArity`), and the tape at most one.

The design classifies each port by how its internal work is accounted for:

- ideal ports (random oracle, ideal cipher, black-box adversary) have no lowering, and the call count is the measure;
- calibrated ports (an AES block, a fixed-curve operation, the RNG) have their price set from a lowering table;
- substituted ports are inlined Caliper code, counted for real.

This classification is a convention recorded here, not a formal notion; substitution needs a linking theorem that does not exist yet (see [Limitations](#limitations-and-open-questions)).

## Transcripts and an Implementation-Free `Exec`

The machine state is Caliper's state without the tape cursor.
The cursor, like every other piece of oracle state, lives in an implementation's hidden state.
A run records its calls in a transcript.
These are excerpts from [Exec.lean](../CaliperOracle/Exec.lean):

```lean
structure Query (ι : Type) (w : ℕ) where
  o : ι
  arg : List (Word w)
  ans : List (Word w)
deriving DecidableEq, Repr

abbrev Transcript (ι : Type) (w : ℕ) := List (Query ι w)
```

`Exec S C c s τ s' t d p` says that from `s`, statement `c` terminates in `s'` with time `t`, net memory change `d` and peak growth `p`, while its oracle calls are exactly `τ`.
The judgment is indexed by the interface `S`, not by an implementation.
It is relational in the answers: it describes what the program does under any answers and says nothing about which answers are likely.
The query rule is:

```lean
  | query {o dsts args s ans}
      (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
      (hans : ans.length = S.cod o) :
      Exec S C (.query o dsts args) s [⟨o, args.map s.regs, ans⟩] (s.setRegs dsts ans)
        (C.query o) 0 0
```

Every other rule is Caliper's, with the empty transcript; `seq` and `while_step` concatenate transcripts.
For a fixed transcript the machine is deterministic (`Exec.deterministic`).
Terminating transcripts are prefix-unique (`Exec.prefix_unique`), which is what the sequencing law rests on.
Most strongly, a program is a deterministic oracle strategy: after any common prefix two runs have either both stopped with equal outcomes or both ask the same next question (`Exec.coherent`).
Caliper's cost and memory metatheory carries over: `peak_le_time`, `net_le_peak`, `straight_time_eq`, `time_le_staticTime_of_loopFree`, and the frame rules `frame_reg`, `frame_buf`, `frame_cap`.
A query is a straight-line, allocation-free instruction with static time `C.query o`.
`Exec.withCostModel` shows that changing prices, port prices included, preserves termination, the final state, both memory costs and the transcript.
`Exec.mapO` and `Exec.of_mapO` identify the runs of a renamed program with the renamed runs of the original, against the restricted interface and table.

Because `Exec` mentions no implementation, a transcript is a replay certificate.
The reference interpreter `run S C H fuel c s st` in [Interp.lean](../CaliperOracle/Interp.lean) runs against a deterministic implementation `H` and records the transcript; its query arm checks the arity premises exactly like `Exec`.
`run_sound`, `run_mono` and `run_complete` relate it to `Exec`, and `wpT_of_run_cert` shows that a recorded transcript certifies the run under any implementation that gives it weight one.
The interpreter demos check by `decide` that wrong argument or destination counts, a repeated destination, an answer of the wrong length, and an oracle abort all give `none`.

## Implementations

An implementation is any Lean function from a call (port, argument words) and a hidden state `σ` to a distribution over an optional answer and the next hidden state.
These are excerpts from [Trace.lean](../CaliperOracle/Trace.lean):

```lean
abbrev Impl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → PMF (Option (List (Word w) × σ))

abbrev DImpl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → Option (List (Word w) × σ)
```

`none` is an oracle abort.
Its mass is lost exactly like the mass of a fault or of divergence, so it covers non-lossless adversaries or an exhausted ideal cipher without special cases.
`σ` is any type in universe 0: there is no countability or measurability condition.
`DImpl` is the executable deterministic fragment (fixed tapes, a real hash, a seeded sampler), and `DImpl.toImpl` its Dirac embedding.
`Impl.comap` restricts an implementation along a port map, and `Impl.sum` runs two side by side on paired hidden states: a left call moves only the left state.

Losslessness says that every well-formed call answers with an answer of the right length almost surely:

```lean
def Impl.Lossless (S : OSpec ι) (I : Impl ι σ w) : Prop :=
  ∀ o x st, x.length = S.dom o →
    ∑' a, ∑' st', I o x st (some (a, st')) * ind (a.length = S.cod o) = 1
```

An implementation's only contact with programs is the weight it gives a transcript:

```lean
noncomputable def trace (I : Impl ι σ w) : σ → Transcript ι w → σ → ℝ≥0∞
  | σ₀, [], σ' => if σ' = σ₀ then 1 else 0
  | σ₀, q :: τ, σ' => ∑' σ₁, I q.o q.arg σ₀ (some (q.ans, σ₁)) * trace I σ₁ τ σ'
```

`trace I σ₀ τ σ'` is the probability that, started in `σ₀` and asked the questions recorded in `τ`, the implementation gives exactly the recorded answers and ends in `σ'`.
It obeys a chain rule in which the hidden state is the only channel between the two halves (`trace_append`).
For a deterministic implementation it is `0` or `1`, decided by replaying the transcript (`trace_toImpl`).
The Kraft inequality (`kraft`) bounds the total likelihood of the transcripts of one deterministic strategy by one, for every implementation.

## The Expectation `wp` and `ProbTriple`

`res S C c s τ` is the unique outcome (final state, time, net, peak) of `c` on the terminating transcript `τ`, or `none`.
The one semantic functional is a countable sum over transcripts and final hidden states.
These are excerpts from [WP.lean](../CaliperOracle/WP.lean):

```lean
noncomputable def wpT (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' τ, ∑' σ', trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => f τ r σ')

noncomputable abbrev wp (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  wpT S I C c s σ₀ (fun _ r σ' => f r σ')
```

The observable may read the transcript (for query counts), the outcome and the final hidden state.
Faults, divergence and aborts contribute nothing, and nothing is conditioned on termination.
No measure theory is involved.
The laws are:

- total terminating mass is at most one, for every implementation (`wpT_one_le_one`, from `kraft` and `Exec.coherent`);
- the sequencing law `wpT_seq` is an equality, from `trace_append` and `Exec.prefix_unique`, with no independence or freshness side condition;
- branching (`wp_ifNZ_true`, `wp_ifNZ_false`) and one call (`wp_query`);
- a weight-one transcript collapses the expectation to a point evaluation (`wpT_of_trace_eq_one`);
- time is unobservable: an observable that ignores elapsed time has the same expectation under every price table (`wpT_withCostModel`), and implementations take neither time nor a cost table as input.

The probabilistic triple is defined in [Logic.lean](../CaliperOracle/Logic.lean):

```lean
def ProbTriple (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ T
```

The first conjunct puts mass one on good outcomes, so faults, divergence and aborts have probability zero.
The second bounds the expected running time.
Assertions read the hidden oracle state through their second argument (the RO table, a tape cursor), which is how oracle-state facts thread through a proof; programs see that state only through answers.
`ProbTriple` quantifies over every initial hidden state satisfying `P`, so keys and functions are sampled through setup ports or lazily rather than fixed in the initial state.
`D` and `M` bound machine memory only; see [Counting calls and oracle memory](#counting-calls-and-oracle-memory).

The other judgments are:

- `Triple S C P c Q T D M`, Caliper's deterministic triple over the empty transcript, for query-free code;
- `TripleD S C H P c Q T D M`, against a deterministic implementation `H`, generalizing today's fixed-tape `Caliper.Triple C tape`;
- `ProbTripleE`, whose time bound is a state-dependent pre-expectation `T` covering the running time plus a post-expectation `G` of the final state; `ProbTriple` is its constant case (`ProbTripleE.iff_probTriple`).

## Rules

### Sequencing

```lean
protected theorem seq {P R Q : State w → σ → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℝ≥0∞}
    {D₁ M₁ D₂ M₂ : ℤ}
    (h₁ : ProbTriple S I C P c₁ R T₁ D₁ M₁) (h₂ : ProbTriple S I C R c₂ Q T₂ D₂ M₂) :
    ProbTriple S I C P (.seq c₁ c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂)) :=
  ProbTripleE.iff_probTriple.mp
    ((ProbTripleE.of_probTriple h₁ T₂).seq (ProbTripleE.iff_probTriple.mpr h₂))
```

The rule holds for every implementation.
The tape needs no unread-tail independence argument here: independence of successive draws is a property of the implementation, and the chain rule threads its hidden state.
The intermediate assertion `R` may mention the hidden oracle state.
`ProbTripleE.seq` threads a state-dependent potential: the first program's post-expectation is the second's pre-expectation.

### Branching

```lean
theorem ifNZ {P Q : State w → σ → Prop} {r : Reg} {a b : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (ha : ProbTriple S I C (fun s st => P s st ∧ s.regs r ≠ 0) a Q T D M)
    (hb : ProbTriple S I C (fun s st => P s st ∧ s.regs r = 0) b Q T D M) :
    ProbTriple S I C P (.ifNZ r a b) Q (C.branch + T) D M := by
```

### One call

```lean
protected theorem query {P Q : State w → σ → Prop} {o : ι} {dsts args : List Reg}
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (hloss : ∀ s st, P s st →
      ∑' a, ∑' st', I o (args.map s.regs) st (some (a, st')) * ind (a.length = S.cod o) = 1)
    (hQ : ∀ s st, P s st → ∀ a st', I o (args.map s.regs) st (some (a, st')) ≠ 0 →
      a.length = S.cod o → Q (s.setRegs dsts a) st') :
    ProbTriple S I C P (.query o dsts args) Q (C.query o) 0 0 := by
```

The call site must be well-shaped (`ha`, `hd`, `hn`), the implementation must answer well-shaped almost surely (`hloss`), and every answer and successor state it can produce must establish `Q` (`hQ`).
`ProbTriple.query_of_lossless` discharges `hloss` from `Impl.Lossless`.

### Bridges and frames

`ProbTriple.of_triple` lifts a deterministic `Triple` into any implementation, with any hidden-state invariant framed; it is the analogue of Caliper's `ProbTriple.of_randomFree`.
`ProbTriple.of_tripleD` turns a `TripleD` into a `ProbTriple` against the Dirac embedding.
`ProbTriple.frame_post`, `frame_reg` and `frame_buf` frame machine-state facts that every run of `c` preserves.
`ProbTriple.conseq` and `ProbTriple.skip` complete the basic set.

### Loops

[Loop.lean](../CaliperOracle/Loop.lean) proves the exact unfolding law `wp_while` from `wpT_seq`, and shows that a loop's expectation is the supremum of its `n`-iteration truncations (`wp_whileNZ_eq_iSup`), because every terminating run has finitely many iterations.
The loop rule is Park induction on a finite, state-dependent potential:

```lean
protected theorem whileNZ (hbr : 1 ≤ C.branch) {Inv J : State w → σ → Prop}
    (V Vg Vb G : State w → σ → ℝ≥0∞) {Dg Mg Db Mb : ℤ}
    (hg : ProbTripleE S I C Inv g J Vg
      (fun s st => C.branch + if s.regs r = 0 then G s st else Vb s st) Dg Mg)
    (hb : ProbTripleE S I C (fun s st => J s st ∧ s.regs r ≠ 0) body Inv Vb V Db Mb)
    (hV : ∀ s st, Inv s st → Vg s st ≤ V s st)
    (hfin : ∀ s st, Inv s st → V s st ≠ ⊤)
    (hmem : Dg + Db ≤ 0) :
    ProbTripleE S I C Inv (.whileNZ g r body) (fun s st => J s st ∧ s.regs r = 0) V G Dg
      (max Mg (Dg + Mb)) := fun s st hs =>
  ⟨whileNZ_mass hbr hg hb hV hfin hmem s st hs, whileNZ_time hg hb hV s st hs⟩
```

Almost-sure termination is derived, not assumed.
With `1 ≤ C.branch` every completed iteration costs at least one unit, so the mass still running after `n` iterations is at most `V / n`.
The potential may read the hidden oracle state, as a rewind-until-success extractor's bound `K / ε(st)` would.
The corollaries are `ProbTriple.whileNZ_measure`, the surely decreasing variant ported from `Caliper.Triple.whileNZ_measure`, and `ProbTriple.whileNZ_geom`, the constant-success-probability bound `(Tg + C.branch + Tb) / q`.

[Retry.lean](../CaliperOracle/Retry.lean) re-proves `Caliper.retryZero` with a constant potential against the stateless uniform sampler:

```lean
theorem retryZero_spec' (C : OCost TapeOp) (r : Reg) :
    ProbTriple tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (retryZero r)
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (C.query .rand + C.branch) : ℝ≥0∞) 0 0 := by
```

It needs no branch-price hypothesis: the almost-sure half is proved at a table with one more unit per branch and transported back with `wp_withCostModel`.
At an old cost table it is literally the statement that `retryZero_spec_of_legacy` obtains from the main library's proof by adequacy (`Retry.retryZero_spec_ofCost`), so the same statement has two independent proofs.
`Retry.retry_then_sample` recovers the expected time 5 of `Examples/Composition.lean`, and `Retry.retry_then_sample_uniform` shows that the draw after a random-length retry is uniform.

## Lifting to a Bigger Oracle World

A subroutine is proved once in the oracle world it uses, then reused in a world with more oracles.
`Embed S I S' J` says that `(S, I)` sits inside `(S', J)`.
It consists of an injective port map whose arities match, a lawful lens onto the part of `J`'s hidden state that `I` sees, and a step law.
This is an excerpt from [Lift.lean](../CaliperOracle/Lift.lean):

```lean
structure Embed (S : OSpec ι) (I : Impl ι σ w) (S' : OSpec κ) (J : Impl κ ρ w) where
  e : ι → κ
  inj : Function.Injective e
  spec : S'.comap e = S
  get : ρ → σ
  put : ρ → σ → ρ
  get_put : ∀ st a, get (put st a) = a
  put_get : ∀ st, put st (get st) = st
  put_put : ∀ st a b, put (put st a) b = put st b
  step : ∀ o x st, J (e o) x st =
    (I o x (get st)).map (Option.map fun p => (p.1, put st p.2))
```

The step law says that a call to `e o` in `J` is a call to `o` in `I` on the viewed state, written back by `put`, with everything outside the view unchanged.
The basic embeddings are `Embed.refl`, the injections `Embed.inl` and `Embed.inr` into a side-by-side world `I.sum J`, restriction `Embed.comap`, and `Embed.ofEmpty` for oracle-free code.
They compose with `Embed.trans`.
A joint world, such as an adversary sharing the random oracle's table, is an embedding too: a lens onto the shared component.

`Embed.trace_map` transports weights: the big implementation's weight on a renamed transcript is the small one's weight from the viewed state, pushed through `put`.
`wp_embed` lifts this to the functional, against the restricted price table `C'.comap E.e`.
The transfer theorem keeps `T`, `D` and `M` unchanged, reads the assertions through the lens, and frames any invariant `R` of the big state that `put` preserves:

```lean
theorem ProbTriple.lift (E : Embed S I S' J) {R : ρ → Prop}
    (hR : ∀ st a, R st → R (E.put st a)) {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I (C'.comap E.e) P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st) ∧ R st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ R st) T D M :=
  ProbTripleE.iff_probTriple.mp ((ProbTripleE.iff_probTriple.mpr h).lift E hR)
```

`ProbTriple.lift_frame` is the case in which the parts of the big state outside the view end as they started (`Embed.Frame`).
`ProbTriple.frame_inl` and `ProbTriple.frame_inr` are the side-by-side cases.
`ProbTripleE.lift`, `Triple.lift` and `TripleD.lift` are the analogues for the other judgments, and `ProbTriple.mapO_iff` is exact transfer along a port renaming.

Changing the implementation of one interface is data refinement.
`ProbTriple.abstract` transfers a specification along a state abstraction `π` whose pushforward is the abstract implementation, step by step.
It covers a counting sampler versus a stateless one, or a cursor versus none.
It does not cover an eagerly versus a lazily sampled random oracle: the pointwise pushforward hypothesis fails there.

### Worked example

[ROReuse.lean](../CaliperOracle/Examples/ROReuse.lean) puts three pieces, each proved once in its own world, into a game over the tape and the random oracle:

1. `sample2`, two uniform draws and their `xor`, proved against `uniformImpl` for every price table (`sample2_spec`).
2. The main library's `Caliper.Examples.swapCode`, whose existing `Caliper.Triple` enters through `Triple.of_legacy` and `ProbTriple.of_triple` (`mix_prob`).
3. The random oracle's consistency spec `lazyRO_hash_extends`.

The game and its price are:

```lean
abbrev G := TapeOp ⊕ ROIdx

abbrev gameSpec : OSpec G := tapeSpec.sum (roSpec 1)

def mix : Stmt G w := Stmt.legacy Caliper.Examples.swapCode swapCode_randomFree

def game : Stmt G w :=
  .seq (sample2.mapO Sum.inl) (.seq mix (.query (.inr .hash) [4] [3]))

def gameTime (C : OCost G) : ℕ :=
  2 * C.query (.inl .rand) + C.bin .xor + 3 * C.mov + C.query (.inr .hash)
```

The specification's postcondition mentions the random oracle's table, `st.2`:

```lean
theorem game_spec (C : OCost G) (T₀ : Table w) :
    ProbTriple gameSpec ((uniformImpl (w := w)).sum (lazyRO 1)) C
      (fun _ st => Table.Extends T₀ st.2) game
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
        st.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.2)
      (gameTime C : ℝ≥0∞) 0 0 := by
```

The proof is three reuses and two applications of `seq`.
The tape subroutine is lifted along `Embed.inl`, at the restricted table, with the table invariant framed:

```lean
    (sample2_spec (C.comap Sum.inl)).lift (Embed.inl (S₂ := roSpec 1) uniformImpl (lazyRO 1))
      (R := fun st => Table.Extends T₀ st.2) fun _ _ h => h
```

The hash step is `lazyRO_hash_extends` lifted along `Embed.inr`, and the legacy swap needs no lift because `Triple.of_legacy` states it in any world.
The lifted price `2 * C.query (.inl .rand) + C.bin .xor` needs no rewriting, because `OCost.comap` reduces by `rfl`.

The same file also proves:

- `game_param`, the game for any implementation of the RO interface meeting a one-call hash contract, instantiated to the lazy RO (`game_spec_of_param`) and to a real hash function (`game_spec_realHash`);
- `sample2_spec_three` and `game_spec_three`, reuse in a three-oracle world `(Tape ⊕ RO) ⊕ Adv`, the first through `Embed.trans`, with the third oracle's state framed;
- an executable replay of `game` against a fixed tape and the seeded random oracle `lazyROD`, checked by `decide`.

The whole game lifts one level further with a two-line proof:

```lean
theorem game_spec_three (C : OCost (G ⊕ μ)) (T₀ : Table w) (a₀ : ν) :
    ProbTriple (gameSpec.sum S₃) (((uniformImpl (w := w)).sum (lazyRO 1)).sum K) C
      (fun _ st => Table.Extends T₀ st.1.2 ∧ st.2 = a₀) (game.mapO Sum.inl)
      (fun s st => (s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
        st.1.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.1.2) ∧ st.2 = a₀)
      (gameTime (C.comap Sum.inl) : ℝ≥0∞) 0 0 :=
  (game_spec (C.comap Sum.inl) T₀).lift
    (Embed.inl (S₂ := S₃) ((uniformImpl (w := w)).sum (lazyRO 1)) K)
    (R := fun st => st.2 = a₀) fun _ _ h => h
```

One deviation from the design's example: `sample2` draws into `r0` and `r1` rather than `r1` and `r2`.
The legacy swap uses `r2` as scratch, so with the design's registers the fact `r3 = r0 ^^^ r1` would not survive and the postcondition would say nothing about the registers.

## The Tape as an Instance

The old tape is one implementation of `tapeSpec`, in three forms.
These are excerpts from [Tape.lean](../CaliperOracle/Tape.lean):

```lean
noncomputable def uniformImpl : Impl TapeOp Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

noncomputable def uniformCursor : Impl TapeOp ℕ w :=
  fun _ _ n => (uniformPMF w).map fun v => some ([v], n + 1)

def tapeD (tape : RandomTape w) : DImpl TapeOp ℕ w := fun _ _ pos => some ([tape pos], pos + 1)
```

`uniformImpl` is the stateless sampler: independence of successive draws is a property of the implementation, so the cursor is gone.
`uniformCursor` is the same law counting its calls, the exact counterpart of the old `uniformTape` with `State.tapePos`.
`tapeD tape` is a fixed tape as an executable deterministic implementation, whose hidden state is the old cursor.
A transcript of `k` one-word draws weighs `(2^w)⁻¹ ^ k` under `uniformImpl` (`trace_uniform`).
`ProbTriple.uniformCursor_iff` moves every cursor-blind specification between the two samplers.

Old programs are translated by `ofOld` (`rand d ↦ query .rand [d] []`, everything else verbatim).
`State.ofOld` forgets the cursor and `State.toOld` restores it.

### Fixed-tape adequacy

Old executions on a tape are exactly the new executions whose transcript the fixed tape replays from the old cursor to the new one:

```lean
theorem fixedTape_adequacy (C : CostModel) (tape : RandomTape w) (c : Caliper.Stmt w)
    (s s' : Caliper.State w) (t : ℕ) (d p : ℤ) :
    Caliper.Exec C tape c s s' t d p ↔
      ∃ τ, Exec tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ (State.ofOld s') t d p ∧
        trace (tapeD tape).toImpl s.tapePos τ s'.tapePos = 1 := by
```

Hence `Caliper.Triple C tape` is a `TripleD` against `tapeD tape` (`Triple.of_legacy_tape`, `Triple.to_legacy_tape`).
`run_adequacy` shows that, fuel for fuel, the oracle interpreter on `ofOld c` against `tapeD tape` computes the old `Caliper.run`, so old interpreter evaluations survive verbatim.
`Stmt.legacy` retypes a `RandomFree` old program into any port type, and `Triple.of_legacy` carries its old triple to a `Triple` against any interface and any price table with the old base costs.

### Probabilistic adequacy

[TapeAdequacy.lean](../CaliperOracle/TapeAdequacy.lean) is the one bridge between the old measure on infinite tapes and the countable transcript sums, and the only module of the library that uses measure theory:

```lean
theorem uniform_adequacy (C : CostModel) (c : Caliper.Stmt w) (s : Caliper.State w)
    (Q : Caliper.State w → ℕ → ℤ → ℤ → Prop) :
    Caliper.resultProb C c s Q =
      wp tapeSpec uniformCursor (OCost.ofCost C) (ofOld c) (State.ofOld s) s.tapePos
        (fun r n => ind (Q (r.1.toOld n) r.2.1 r.2.2.1 r.2.2.2)) := by
```

The old event is a disjoint union, over terminating transcripts, of tape cylinders that fix the words read from the cursor.
Each cylinder's mass is the transcript's weight, and countable additivity over `Transcript TapeOp w` finishes the proof.
`ProbTriple.of_legacy` and `ProbTriple.to_legacy` (together `ProbTriple.legacy_iff`) show that old probabilistic triples are exactly the new ones against `uniformCursor`.
For example, `retryZero_spec_of_legacy` imports `Caliper.retryZero_spec` unchanged.

## The Random Oracle

[RO.lean](../CaliperOracle/RO.lean) implements a lazily sampled, programmable random oracle over `k`-word inputs.
`roSpec k` has two ports: `hash : k → 1`, and `program : k + 1 → 1`, which takes an input and a value and answers a success flag.
The hidden state is a partial function table:

```lean
abbrev Table (w : ℕ) := List (Word w) → Option (Word w)
```

```lean
noncomputable def lazyRO (k : ℕ) : Impl ROIdx (Table w) w
  | .hash, x, T =>
    match T x with
    | some y => PMF.pure (some ([y], T))
    | none => (roUniform w).map fun y => some ([y], Function.update T x (some y))
  | .program, x, T =>
    match x[k]? with
    | none => PMF.pure none
    | some v =>
      match T (x.take k) with
      | some _ => PMF.pure (some ([0], T))
      | none => PMF.pure (some ([1], Function.update T (x.take k) (some v)))
```

`hash` answers a cached value, or samples a uniform word on a miss and caches it.
`program` writes its value only at a fresh point (flag `1`) and otherwise leaves the table alone (flag `0`).
Splitting the argument into key and value is well-defined because `Exec` enforces the arity `k + 1`.
`lazyRO_lossless` proves losslessness.
The one-call consistency specification says that the table maps the input to the returned register, every other point is unchanged, and a cached point answers its cached value:

```lean
theorem lazyRO_consistent {k : ℕ} (C : OCost ROIdx) {dst : Reg} {srcs : List Reg}
    (hk : srcs.length = k) (x : List (Word w)) (T₀ : Table w) :
    ProbTriple (roSpec k) (lazyRO k) C (fun s T => srcs.map s.regs = x ∧ T = T₀)
      (.query .hash [dst] srcs)
      (fun s T => T x = some (s.regs dst) ∧ (∀ y, y ≠ x → T y = T₀ y) ∧
        ∀ u, T₀ x = some u → s.regs dst = u)
      (C.query .hash) 0 0 :=
```

`lazyRO_hash_extends` is the composable form, threading "earlier answers stay fixed" through chains of calls, and `lazyRO_program_consistent` is the programming counterpart.
`realHash H` implements the same interface statelessly from any Lean function `H`, with programming always failing; `realHash_consistent` is its spec.
`lazyROD k` is an executable version with its coins in the hidden state; every seeded step is a possible step of `lazyRO` (`lazyROD_trace_ne_zero`), and a repeated hash consumes no coin (`lazyROD_hash_repeat`).

## Counting Calls and Oracle Memory

[Count.lean](../CaliperOracle/Count.lean) measures oracle use beyond the running time.
`queries o τ` counts the calls to port `o`, and its expectation is a transcript observable of `wpT`.
A time bound bounds the expected call count: `C.query o · E[#calls to o] ≤ T` (`ProbTriple.expected_queries_le`).

`D` and `M` in `ProbTriple` count machine buffers only.
A program can park words in an oracle's hidden state at net and peak zero.
Oracle-held memory is measured separately: `Impl.SizeBounded size growth` says each call to port `o` grows a user-chosen size of the hidden state by at most `growth o`.
Then the size grows at most by the transcript's growth along every transcript of positive weight (`trace_size_le`).
The expected final size is at most the initial size plus `k · T` when growth is priced at rate `k` (`ProbTriple.expected_size_le`).
Growth-0 ports keep any size bound (`ProbTriple.size_le_of_growth_zero`), which is the condition for a space claim about Caliper memory alone.

## What Is Proved

No module of the library contains `sorry`.
[Test/Axioms.lean](../CaliperOracle/Test/Axioms.lean), built with `lake build CaliperOracle.Test.Axioms`, prints the axioms of the headline theorems of every module.
Its `#audit_oracle_axioms` command scans every theorem declared in a `CaliperOracle.*` module and fails the build if any depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` included).
When this page was written it checked 1211 theorems, all within the standard three axioms.

The proved results include:

- the syntax, arity and cost layer, including `Exec.words_le_time`;
- `Exec` metatheory: determinism, prefix uniqueness, coherence, cost-model independence, renaming, and Caliper's cost, memory and frame lemmas;
- the transcript weights, `trace_append`, the 0/1 law for deterministic implementations, and Kraft;
- `wpT_seq`, the branching and query laws, and `wpT_withCostModel`;
- `ProbTriple` consequence, skip, `seq`, `ifNZ`, `query`, the frame rules, `of_triple` and `of_tripleD`; `ProbTripleE` and its `seq`;
- the interpreter's soundness, fuel monotonicity and completeness;
- the loop unfolding and truncation laws, the Park rule with derived almost-sure termination, `whileNZ_measure` and `whileNZ_geom`;
- the tape instance, fixed-tape and interpreter adequacy, `Triple.of_legacy`, probabilistic adequacy and `ProbTriple.of_legacy`/`to_legacy`;
- embeddings, `ProbTriple.lift`, `Triple.lift`, `TripleD.lift`, the frames and `ProbTriple.abstract`;
- the lazy and real random oracles and their specs;
- query counts, oracle traffic and oracle-memory bounds;
- the worked example, its parametric variant and its three-oracle reuse.

## Limitations and Open Questions

### Not yet implemented

These design items are absent from the prototype:

- the rest of the deterministic `Triple` rule set: only consequence, skip, sequencing, the frame rules and `Triple.lift` are proved, so deterministic loops and branches enter through `Triple.of_legacy` or the probabilistic rules;
- `ProbTriple.of_countable_cases` over transcript classes, and the worst-case-over-answers judgment `UTriple` with `ProbTriple.of_uniform`;
- further instances: a concrete group, the generic group model, keyed AES, an ideal cipher, a rewindable adversary, a forkable random oracle, and an eager random oracle with an initial-distribution judgment and the lazy/eager equivalence;
- a theorem or example lifting generic `[HasTape ι]` code through an `Embed` whose port map is constantly `HasTape.tape`;
- a combined machine-plus-oracle memory judgment.

### Out of scope

- No backend consumes `Caliper.Oracle.Stmt`, and the [Compilation Contract](04-compilation.md) has no row for `query` yet.
  The design's lowering marshals `dom o` words into fixed argument slots, makes a direct call, and unmarshals `cod o` words; ideal ports have no lowering at all.
- There is no linking theorem substituting Caliper code for a port, so absolute bounds for concrete oracles, and charging a simulator for its table, are not available.
- There is no relational or game-hop logic (identical-until-bad, real hash versus random oracle).
- There is no bridge to VCVio, and no resumption semantics for adversaries written as Caliper code.
- The main library is not migrated: `Caliper.Stmt` still has `rand`, `State` still has `tapePos`, and `CostModel.rand` is still live there.

### Semantic choices to keep in mind

- `ProbTriple` quantifies over every initial hidden state, so an eager random oracle whose state is the sampled function gets worst-case semantics.
- Aborts count as faults in the almost-sure conjunct.
- `D` and `M` exclude oracle-held memory.
- Hidden states live in universe 0.

### Open questions

The design leaves these questions to the owner:

1. Pricing: a per-port table (default 1, calibratable), or exactly one unit per call with calibration only through linking?
2. Oracle memory: keep it outside `D`/`M` with footprint lemmas, add a combined judgment, or forbid non-zero-growth ports in pure-Caliper claims?
3. Initial oracle state: keep the universally quantified initial state with setup ports, plus an initial-distribution judgment for eager presentations, or give games an initial distribution by default?
4. Adversaries: a Lean strategy with its coins in its state, or Caliper-code adversaries, which need resumption semantics and linking?
5. Expected-time adversaries under rewinding: is worst-case per-step pricing enough?
6. Layout: keep the separate `lean_lib CaliperOracle`, or move to `Caliper/Oracle/*` imported from `Caliper.lean`?
7. End state: does the migration eventually land on `main`, removing `State.tapePos` and `CostModel.rand`, or does the oracle layer stay a sibling connected by adequacy?
8. Aborts: faults in the almost-sure conjunct, or a separate observable?
9. VCVio: an in-house mirror with an optional bridge, or a direct dependency?
10. Linking: needed for the first security proofs, or are oracle-relative bounds enough initially?
11. Universes: is `σ : Type` acceptable for adversary states, with `ULift` otherwise?
12. Arity representation: `List Reg` with semantic and decidable checks, or `Fin`-indexed register vectors in the syntax?

## Files

| File | Contents |
|---|---|
| [CaliperOracle.lean](../CaliperOracle.lean) | Library root: module overview and the list of design items not yet implemented |
| [Syntax.lean](../CaliperOracle/Syntax.lean) | `OSpec`, `Stmt ι w`, `mapO`, `UsesOnly`/`WellArity`/`Writes`/`Touches`/`Straight`, `OCost`, `Admissible`, `HonestFor`, `AdmissibleFor`, `TapeOp`/`tapeSpec`/`HasTape` |
| [Exec.lean](../CaliperOracle/Exec.lean) | `State`, `Query`, `Transcript`, `Exec S C` and its metatheory, `Exec.words_le_time` |
| [Trace.lean](../CaliperOracle/Trace.lean) | `Impl`, `DImpl`, `Lossless`, `comap`/`sum`, `trace`, `trace_append`, `trace_toImpl`, `kraft` |
| [WP.lean](../CaliperOracle/WP.lean) | `res`, `wpT`/`wp`, Kraft, `wpT_seq`, branching, `wp_query`, `wpT_withCostModel` |
| [Logic.lean](../CaliperOracle/Logic.lean) | `Triple`, `TripleD`, `ProbTriple`, `ProbTripleE` and their rules |
| [Interp.lean](../CaliperOracle/Interp.lean) | `run`, `run_sound`, `run_mono`, `run_complete`, replay certificates, `decide` demos |
| [Loop.lean](../CaliperOracle/Loop.lean) | `wp_while`, truncation, the Park rule `ProbTripleE.whileNZ`, `whileNZ_measure`, `whileNZ_geom` |
| [Retry.lean](../CaliperOracle/Retry.lean) | `retryZero` re-proved with the Park rule; `retry_then_sample` |
| [Tape.lean](../CaliperOracle/Tape.lean) | `uniformImpl`, `uniformCursor`, `tapeD`, `ofOld`, `fixedTape_adequacy`, `run_adequacy`, `Stmt.legacy`, `Triple.of_legacy` |
| [TapeAdequacy.lean](../CaliperOracle/TapeAdequacy.lean) | `uniform_adequacy`, `ProbTriple.of_legacy`, `ProbTriple.to_legacy` |
| [Lift.lean](../CaliperOracle/Lift.lean) | `Embed`, `trace_map`, `wp_embed`, `ProbTriple.lift`, `Triple.lift`, `TripleD.lift`, `ProbTriple.abstract` |
| [RO.lean](../CaliperOracle/RO.lean) | `roSpec`, `lazyRO`, `realHash`, `lazyROD` and their specs |
| [Count.lean](../CaliperOracle/Count.lean) | Query counts, expected oracle traffic, `Impl.SizeBounded` and footprint bounds |
| [Examples/ROReuse.lean](../CaliperOracle/Examples/ROReuse.lean) | The worked example `game_spec`, its parametric and three-oracle variants, an executable replay |
| [Test/Axioms.lean](../CaliperOracle/Test/Axioms.lean) | Axiom audit of every theorem in the library |
