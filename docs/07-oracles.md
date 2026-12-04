# Oracles

[Documentation](00-overview.md)

Caliper's machine is an oracle machine.
`Stmt ι w` is parametric in the port type `ι` of an oracle interface, its one input instruction is the call `query`, and the random tape is one interface among many.
This chapter describes what the Lean sources contain: the interface and call layer in [Core.lean](../Caliper/Core.lean), implementations and the expectation functional ([Impl.lean](../Caliper/Impl.lean), [WP.lean](../Caliper/WP.lean)), the program logic ([ProbTriple.lean](../Caliper/ProbTriple.lean), [Loop.lean](../Caliper/Loop.lean)), reuse across oracle worlds ([Lift.lean](../Caliper/Lift.lean)), the tape and the random oracle as instances ([Uniform.lean](../Caliper/Uniform.lean), [Tape.lean](../Caliper/Tape.lean), [RO.lean](../CaliperExamples/RO.lean)), call counting ([Count.lean](../Caliper/Count.lean)), and linking Caliper code in for an oracle ([Link.lean](../Caliper/Link.lean)).

The original design note, [the oracle design](design/oracles.md), is historical: it describes a separate prototype library with per-port prices and oracle-memory accounting, both since dropped.
The linking layer follows [the linking design](design/linking.md).
Four owner decisions fix the current shape:

- **D1. Every call costs exactly 1.** There is no per-port price table; the call rule charges the literal `1`, and `CostModel` has no entry for calls.
- **D2. Oracles are computationally magic.** What an implementation computes and the state it keeps are not accounted. What is accounted is the number of calls, at most the running time.
- **D3. Adversaries are Caliper code.** Extractors, simulators and reductions are Caliper programs that run adversary code, answer its calls with their own code (linking) and rewind it by running it again with replayed answers.
- **D4. One machine.** The oracle machine replaced the old `rand` instruction and the tape cursor in the machine state; there is no separate oracle library and no measure on infinite tapes.

## Interfaces and the Query Instruction

An interface gives each port its argument and answer arity in words.
The port type is a type parameter, so interfaces over sum types compose definitionally:

```lean
structure OSpec (ι : Type) where
  dom : ι → ℕ
  cod : ι → ℕ

def OSpec.comap (S : OSpec κ) (e : ι → κ) : OSpec ι := ⟨S.dom ∘ e, S.cod ∘ e⟩

def OSpec.sum (S₁ : OSpec ι) (S₂ : OSpec κ) : OSpec (ι ⊕ κ) :=
  ⟨Sum.elim S₁.dom S₂.dom, Sum.elim S₁.cod S₂.cod⟩
```

`query o dsts args` sends the words in registers `args` to port `o` and writes the answer words into `dsts`.
Ports are syntax, exactly like registers and buffer names, so `UsesOnly`, `WellArity`, `Writes` and `Touches` are structural and decidable.
A query reads `args`, writes `dsts`, and touches no buffer.
`Stmt.mapO e` renames ports along `e : ι → κ`; it is a functor (`Stmt.mapO_id`, `Stmt.mapO_comp`).
`Stmt.QueryFree` code can be retyped to `Stmt Empty w` (`Stmt.toEmpty`), and its runs are runs against every interface (`Exec.respec_of_queryFree`).

The tape is the one-port interface `rand : 0 → 1`, and generic code draws through the class `HasTape ι`, which designates a tape port:

```lean
inductive TapeOp where
  | rand

def tapeSpec : OSpec TapeOp := ⟨fun _ => 0, fun _ => 1⟩

abbrev Stmt.rand [HasTape ι] (d : Reg) : Stmt ι w := .query HasTape.tape [d] []
```

## Arity and Cost

The call rule of `Exec` has four premises: as many argument registers as `S.dom o`, as many destinations as `S.cod o`, no repeated destination, and an answer of length `S.cod o`.
A call violating any of them has no derivation: it faults, like an out-of-range `memLoad`.
An implementation returning an answer of the wrong length therefore produces a fault, not a silently truncated answer.
`Stmt.WellArity` is the decidable static check on the first three: it rules out ill-shaped call sites ahead of time, and `Exec.not_query_of_not_wellArity` states that an ill-shaped call site has no run.
The fourth premise is about the implementation, not the program, and no static check covers it: an implementation that answers a well-shaped call with a list of the wrong length still makes that run fault (the interpreter checks the length at every call).
`Impl.Lossless` on well-shaped inputs excludes aborts and wrong answer lengths almost surely.
One call to port `o` moves exactly `S.dom o + S.cod o` words (`Exec.query_arity`).

A call costs exactly one time unit and is memory-neutral, whatever the cost table, the port, the words it moves or the implementation (D1).
Hence a run makes at most as many calls as its running time (`Exec.length_le_time`), and a bound proved for one oracle world keeps its value verbatim when the code is lifted into a bigger one: nothing is repriced.
What an implementation does inside a call is free (D2): a hash, an ideal cipher or an adversary oracle is a black box whose price is the call.
Concrete oracles are charged for real by linking Caliper code in for them (below), and that code is counted like any code.

## Transcripts and an Implementation-Free `Exec`

A run records its calls in a transcript:

```lean
structure Query (ι : Type) (w : ℕ) where
  o : ι
  arg : List (Word w)
  ans : List (Word w)

abbrev Transcript (ι : Type) (w : ℕ) := List (Query ι w)
```

`Exec S C c s τ s' t d p` says that from `s`, statement `c` terminates in `s'` with time `t`, net memory change `d` and peak growth `p`, while its oracle calls are exactly `τ`.
The judgment is indexed by the interface `S`, not by an implementation: it describes what the program does under any answers and says nothing about which answers are likely.
The call rule is:

```lean
  | query {o dsts args s ans}
      (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
      (hans : ans.length = S.cod o) :
      Exec S C (.query o dsts args) s [⟨o, args.map s.regs, ans⟩] (s.setRegs dsts ans) 1 0 0
```

Every other rule has the empty transcript; `seq` and `while_step` concatenate transcripts.
For a fixed transcript the machine is deterministic (`Exec.deterministic`), and terminating transcripts are prefix-unique (`Exec.prefix_unique`), which is what the sequencing law rests on.
Most strongly, a program is a deterministic oracle strategy: after any common prefix two runs have either both stopped with equal outcomes or both ask the same next question (`Exec.coherent`).
Caliper's cost and memory metatheory holds for every interface: `peak_le_time`, `net_le_peak`, `straight_time_eq`, `time_le_staticTime_of_loopFree`, and the frame rules.
`Exec.withCostModel` shows that changing prices preserves termination, the final state, both memory costs and the transcript.

Because `Exec` mentions no implementation, a transcript is a replay certificate.
The reference interpreter `run S C H fuel c s st` runs against a deterministic implementation `H` and records the transcript; its call arm checks the arity premises exactly like `Exec`.
`run_sound`, `run_mono` and `run_complete` relate it to `Exec`, and `wpT_of_run_cert` shows that a recorded transcript certifies the run under any implementation that gives it weight one.
[CaliperExamples/Interpreter.lean](../CaliperExamples/Interpreter.lean) checks by `decide` that wrong argument or destination counts, a repeated destination, an answer of the wrong length, and an oracle abort all give `none`.

## Implementations

An implementation is any Lean function from a call (port, argument words) and a hidden state `σ` to a distribution over an optional answer and the next hidden state:

```lean
abbrev Impl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → PMF (Option (List (Word w) × σ))

abbrev DImpl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → Option (List (Word w) × σ)
```

`none` is an oracle abort; its mass is lost exactly like the mass of a fault or of divergence.
`σ` is any type: there is no countability or measurability condition.
`DImpl` is the executable deterministic fragment (fixed tapes, a real hash, a seeded sampler), and `DImpl.toImpl` its Dirac embedding.
`Impl.comap` restricts an implementation along a port map, and `Impl.sum` runs two side by side on paired hidden states: a left call moves only the left state.
`Impl.Lossless S I` says that every well-formed call answers with an answer of the right length almost surely.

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
The one semantic functional is a countable sum over transcripts and final hidden states:

```lean
noncomputable def wpT (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' τ, ∑' σ', trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => f τ r σ')

noncomputable abbrev wp (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  wpT S I C c s σ₀ (fun _ r σ' => f r σ')
```

The observable may read the transcript (for call counts), the outcome and the final hidden state.
Faults, divergence and aborts contribute nothing, and nothing is conditioned on termination.
No measure theory is involved.
The laws are:

- total terminating mass is at most one, for every implementation (`wpT_one_le_one`, from `kraft` and `Exec.coherent`);
- the sequencing law `wpT_seq` is an equality, from `trace_append` and `Exec.prefix_unique`, with no independence or freshness side condition;
- branching (`wp_ifNZ_true`, `wp_ifNZ_false`) and one call (`wpT_query`, `wp_query`; as one oracle step, `wpT_query_callExp`);
- a weight-one transcript collapses the expectation to a point evaluation (`wpT_of_trace_eq_one`, `wp_of_exec_nil`);
- time is unobservable: an observable that ignores elapsed time has the same expectation under every price table (`wpT_withCostModel`), and implementations take neither time nor a cost table as input.

The probabilistic triple is:

```lean
def ProbTriple (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ T
```

The first conjunct puts mass one on good outcomes, so faults, divergence and aborts have probability zero.
The second bounds the expected running time.
Assertions read the hidden oracle state through their second argument (the RO table, a tape cursor), which is how oracle-state facts thread through a proof; programs see that state only through answers.
`ProbTriple` quantifies over every initial hidden state satisfying `P`, so keys and functions are sampled through setup ports or lazily rather than fixed in the initial state.
`D` and `M` bound the program's own buffers; an implementation's hidden state is outside the memory metric (D2).

The other judgments are:

- `Triple S C P c Q T D M`, the deterministic triple over the empty transcript, for query-free code, with the full per-instruction rule set ([Triple.lean](../Caliper/Triple.lean));
- `TripleD S C H P c Q T D M`, against a deterministic implementation `H`; the fixed-tape triple is `TripleD tapeSpec C (tapeD tape)`, the cursor being the hidden state;
- `ProbTripleE`, whose time bound is a state-dependent pre-expectation `T` covering the running time plus a post-expectation `G` of the final state; `ProbTriple` is its constant case (`ProbTripleE.iff_probTriple`).

## Rules

**Sequencing.** `ProbTriple.seq` gives `T₁ + T₂`, `D₁ + D₂` and `max M₁ (D₁ + M₂)` for every implementation.
Independence of successive draws is a property of the implementation, and the chain rule threads its hidden state; the intermediate assertion may mention that state.
`ProbTripleE.seq` threads a state-dependent potential: the first program's post-expectation is the second's pre-expectation.

**Branching.** `ProbTriple.ifNZ` adds one `C.branch` to the bound of the taken branch.

**One call.**

```lean
protected theorem query {P Q : State w → σ → Prop} {o : ι} {dsts args : List Reg}
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (hloss : ∀ s st, P s st →
      ∑' a, ∑' st', I o (args.map s.regs) st (some (a, st')) * ind (a.length = S.cod o) = 1)
    (hQ : ∀ s st, P s st → ∀ a st', I o (args.map s.regs) st (some (a, st')) ≠ 0 →
      a.length = S.cod o → Q (s.setRegs dsts a) st') :
    ProbTriple S I C P (.query o dsts args) Q 1 0 0 := by
```

The call site must be well-shaped, the implementation must answer well-shaped almost surely (`ProbTriple.query_of_lossless` discharges this from `Impl.Lossless`), and every answer and successor state it can produce must establish `Q`.
For the tape, `ProbTriple.rand` is the draw rule: every word must establish the postcondition.

**Bridges and frames.** `ProbTriple.of_triple` lifts a deterministic `Triple` into any implementation, with any hidden-state invariant framed.
`ProbTriple.of_tripleD` turns a `TripleD` into a `ProbTriple` against the Dirac embedding.
`ProbTriple.of_mass_bound` combines almost-sure termination with a worst-case bound `Stmt.Bound`, and `ProbTriple.of_exec` handles deterministic code.
`ProbTriple.frame_post`, `frame_reg` and `frame_buf` frame machine-state facts that every run preserves.

**Loops.** [Loop.lean](../Caliper/Loop.lean) proves the exact unfolding law `wp_while` from `wpT_seq`, and shows that a loop's expectation is the supremum of its `n`-iteration truncations (`wp_whileNZ_eq_iSup`).
The loop rule `ProbTripleE.whileNZ` is Park induction on a finite, state-dependent potential.
Almost-sure termination is derived, not assumed: with `1 ≤ C.branch` every completed iteration costs at least one unit, so the mass still running after `n` iterations is at most `V / n`.
The potential may read the hidden oracle state, as a rewind-until-success extractor's bound `K / ε(st)` would.
The corollaries are `ProbTriple.whileNZ_measure`, the surely decreasing variant, and `ProbTriple.whileNZ_geom`, the constant-success-probability bound.
[Retry.lean](../Caliper/Retry.lean) proves `retryZero` with a constant potential; its exact geometric runtime law is in [Randomness](06-randomness.md).

## The Tape as an Instance

The tape is one interface with three implementations:

```lean
noncomputable def uniformImpl : Impl TapeOp Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

noncomputable def uniformCursor : Impl TapeOp ℕ w :=
  fun _ _ n => (uniformPMF w).map fun v => some ([v], n + 1)

def tapeD (tape : RandomTape w) : DImpl TapeOp ℕ w := fun _ _ pos => some ([tape pos], pos + 1)
```

`uniformImpl` is the stateless sampler; `uniformCursor` is the same law counting its calls, and `ProbTriple.uniformCursor_iff` moves every cursor-blind specification between the two.
`tapeD tape` is a fixed tape as an executable deterministic implementation, whose hidden state is the cursor.
A transcript of `k` one-word draws weighs `(2^w)⁻¹ ^ k` under `uniformImpl` (`trace_uniform`).

## Lifting to a Bigger Oracle World

A subroutine is proved once in the oracle world it uses, then reused in a world with more oracles.
`Embed S I S' J` says that `(S, I)` sits inside `(S', J)`: an injective port map with matching arities, a lawful lens onto the part of `J`'s hidden state that `I` sees, and a step law:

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

The basic embeddings are `Embed.refl`, the injections `Embed.inl` and `Embed.inr` into a side-by-side world `I.sum J`, restriction `Embed.comap`, and `Embed.ofEmpty` for oracle-free code; they compose with `Embed.trans`.
`Embed.trace_map` transports weights, and `wp_embed` lifts this to the functional.
The transfer theorem keeps `T`, `D` and `M` unchanged (every call costs 1 in both worlds), reads the assertions through the lens, and frames any invariant `R` of the big state that `put` preserves:

```lean
theorem ProbTriple.lift (E : Embed S I S' J) {R : ρ → Prop}
    (hR : ∀ st a, R st → R (E.put st a)) {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I C' P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st) ∧ R st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ R st) T D M :=
  ProbTripleE.iff_probTriple.mp ((ProbTripleE.iff_probTriple.mpr h).lift E hR)
```

`ProbTriple.lift_frame`, `frame_inl` and `frame_inr` are the framed cases; `ProbTripleE.lift` and `TripleD.lift` are the analogues for the other judgments, and `ProbTriple.mapO_iff` is exact transfer along a port renaming.
Changing the implementation of one interface is data refinement: `ProbTriple.abstract` transfers a specification along a state abstraction whose pushforward is the abstract implementation, step by step (a counting sampler versus a stateless one).
It does not cover an eagerly versus a lazily sampled random oracle.

[CaliperExamples/ROReuse.lean](../CaliperExamples/ROReuse.lean) puts three pieces, each proved once in its own world, into a game over the tape and the random oracle: `sample2` (two draws and their `xor`, against `uniformImpl`), the library's deterministic `Caliper.Examples.swapCode` (its `Triple`, through `ProbTriple.of_triple`), and the random oracle's `lazyRO_hash_extends`.
The game is `sample2.mapO Sum.inl ;; mix ;; .query (.inr .hash) [4] [3]` over `tapeSpec.sum (roSpec 1)`, at time `2 + C.bin .xor + 3 * C.mov + 1`, and `game_spec`'s postcondition mentions the RO table.
The same file proves the game for any implementation of the RO interface meeting a one-call contract (`game_param`, instantiated to the lazy RO and to a real hash), reuse in a three-oracle world, and an executable replay against a fixed tape and the seeded oracle `lazyROD`.

## The Random Oracle

[RO.lean](../CaliperExamples/RO.lean) implements a lazily sampled, programmable random oracle over `k`-word inputs.
`roSpec k` has two ports: `hash : k → 1`, and `program : k + 1 → 1`, which takes an input and a value and answers a success flag.
The hidden state is a partial function table `Table w := List (Word w) → Option (Word w)`.
`hash` answers a cached value, or samples a uniform word on a miss and caches it; `program` writes its value only at a fresh point (flag `1`) and otherwise leaves the table alone (flag `0`).
The one-call consistency specification says that the table maps the input to the returned register, every other point is unchanged, and a cached point answers its cached value:

```lean
theorem lazyRO_consistent {k : ℕ} (C : CostModel) {dst : Reg} {srcs : List Reg}
    (hk : srcs.length = k) (x : List (Word w)) (T₀ : Table w) :
    ProbTriple (roSpec k) (lazyRO k) C (fun s T => srcs.map s.regs = x ∧ T = T₀)
      (.query .hash [dst] srcs)
      (fun s T => T x = some (s.regs dst) ∧ (∀ y, y ≠ x → T y = T₀ y) ∧
        ∀ u, T₀ x = some u → s.regs dst = u)
      1 0 0 :=
```

`lazyRO_hash_extends` is the composable form, and `lazyRO_program_consistent` the programming counterpart.
`realHash H` implements the same interface statelessly from any Lean function `H`, with programming always failing.
`lazyROD k` is an executable version with its coins in the hidden state; every seeded step is a possible step of `lazyRO` (`lazyROD_trace_ne_zero`), and a repeated hash consumes no coin (`lazyROD_hash_repeat`).
The table is oracle state: it is outside the memory metric, and a call costs one unit whether it hits or misses.

## Counting Calls

`queries o τ` counts the calls to port `o`, and its expectation is a transcript observable of `wpT`.
Every call costs one unit, so surely a run makes at most as many calls as its running time (`Exec.length_le_time`, `Exec.queries_le_time`), and a time bound bounds the expected number of calls (`ProbTriple.expected_length_le`) and the expected number of calls to each port (`ProbTriple.expected_queries_le`): the `q_H`, `q_A` of a reduction.
Oracle memory is not measured: words a program parks in an oracle's hidden state are free, like the oracle's own computation (D2).
A space claim about Caliper code is a claim about its buffers and registers.

## Linking: Caliper Code for an Oracle

[Link.lean](../Caliper/Link.lean) substitutes Caliper code for an oracle port, with spec and time transfer (D3).
A handler gives code for each call site, and substitution is homomorphic except at calls:

```lean
abbrev Handler (ι κ : Type) (w : ℕ) := κ → List Reg → List Reg → Stmt ι w

def Stmt.link (h : Handler ι κ w) (c : Stmt (ι ⊕ κ) w) : Stmt ι w :=
  c.subst (Handler.sum Handler.pass h)
```

The linking theorem transfers a specification proved against the abstract oracle `J` to the linked code against the concrete world `I`.
Each call becomes at most `K` time units of handler code, so the expected time is `K · T`; the handler's private memory adds at most `Mh` to the peak:

```lean
theorem ProbTriple.subst (hI : Implements S I C SJ J h F α Inv K Mh) (hK : 1 ≤ K)
    {c : Stmt κ w} (hc : c.Avoids F) (hw : c.WellArity SJ) {P Q : State w → ρ → Prop}
    (hQ : ∀ s s' ρ₀, F.AgreeOff s s' → Q s ρ₀ → Q s' ρ₀) {T : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple SJ J C P c Q T D M) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (α s σ₀)) (c.subst h)
      (fun s σ₀ => Inv s ∧ Q s (α s σ₀)) (K * T) D (M + Mh) := by
```

The pieces are:


- **Handlers.** A handler `h : Handler ι κ w` is a macro: code over `ι` for each call site (port, destination registers, argument registers) of a `κ` port. `Stmt.subst h` replaces every call by its expansion; `Stmt.link h` on `Stmt (ι ⊕ κ) w` keeps the `ι` ports (`Handler.sum Handler.pass h`).
- **Separation.** A `Footprint` names the handler-private registers and buffers (`Footprint.above nR nB`: everything at or above `nR`, `nB`). The linked code must satisfy the decidable `Stmt.Avoids F`, and every handler obligation is quantified over well-shaped call sites (`CallSite`).
- **The sure half.** `HandlerSafe`: each expansion writes, outside the footprint, only its destinations, touches only private buffers, keeps the handler invariant, takes at most `K` time, is memory-neutral and peaks at most `Mh`. `Exec.subst_sim` projects every run of `c.subst h` to a run of `c`; `Exec.subst_sim_track` also carries a ghost of the handler state along the abstract transcript. Worst-case resources transfer by `Stmt.Bound.subst`: time `K · T`, net `D`, peak `M + Mh`.
- **Implements.** `Implements` adds an abstraction `α` of the private state and the exact per-call equation: the law of the answer the expansion leaves in the destinations, with the abstraction afterwards, is one step of the abstract oracle (`Impl.callExp`). `Implements.pass`: calls implement themselves. `Implements.sum_pass`: over a stateless outer world, an implementation of `κ` extends to the sum handler that passes the outer calls through.
- **The coupling.** `Implements.coupled`: the linked code against `I` and the original code against `J` are two-sidedly coupled along `LinkRel`, by one induction on the statement. Observables equal along the relation have equal expectations (`Coupled.eq`).
- **Linking theorems.** `ProbTriple.subst` (expected time `K · T`, net `D`, peak `M + Mh`), `ProbTriple.subst'` (time `T + (K - 1) · N` with `N` the expected call count), and `ProbTriple.link` for sum worlds.
- **Logs and adversaries.** `Impl.record J q` is `J` with a per-port answer log that aborts when full. An adversary's contract `Stmt.AdvContract` is worst-case resources over every answer and almost-sure termination against every lossless oracle; `AdvContract.probTriple` and `probTriple_record` turn it into the triples the linking theorem consumes.
- **Replay determinism.** `Exec.next_query_eq`, `Exec.agree_of_answers`: same answers, same questions.

### Worked example: linking a sum world

[CaliperExamples/Linking.lean](../CaliperExamples/Linking.lean) specifies a program `mixC` over `TapeOp ⊕ Unit` once, against `uniformImpl.sum saltIdeal` (a fresh-salt port), implements the salt port by a tape draw (`saltH_implements`), lifts that with `Implements.sum_pass`, and obtains the spec of the tape-only program `mixC.link saltH` from `ProbTriple.link` (`mixC_link_spec`), with nothing about `mixC` re-proved.

### Worked example: a rewinding extractor

[CaliperExamples/Rewind.lean](../CaliperExamples/Rewind.lean) runs **arbitrary adversary code** `A : Stmt AdvIdx w`, known only through its contract and the static discipline, inside the forking extractor `forkE`: a Caliper program over the tape that runs `A` with a logging handler, rewinds (restores `A`'s registers, frees its buffers), and runs `A` again with a replaying handler.
Each log is a buffer resized once to length `TA` with a fill register: logging stores the answer at the fill index and increments it, so the store's bounds check is the log-full check, failing exactly where the abstract record `Impl.record` aborts.
The replay returns the logged coins by position, before and after the fork point, while the coin log lasts, then fresh coins; it returns every logged hash answer except the last, and the last logged hash query (the fork point) and every later hash query are answered freshly from the tape.

The contract ([Link.lean](../Caliper/Link.lean)) is worst-case resources over every answer plus almost-sure termination against every lossless oracle:

```lean
structure Stmt.AdvContract (SA : OSpec κ) (C : CostModel) (P Q : State w → Prop)
    (A : Stmt κ w) (T : ℕ) (D M : ℤ) : Prop where
  bound : A.Bound SA C P T D M
  ast : ∀ (ρ : Type) (J : Impl κ ρ w), J.Lossless SA → ∀ s ρ₀, P s →
    wp SA J C A s ρ₀ (fun r _ => ind (Q r.1)) = 1
```

The law of the extractor needs only the static discipline: `A` avoids the extractor's footprint and is well-shaped.
Its left side is the extractor, a tape program, against the uniform tape; its right side runs `A` twice against the abstract oracles, the second run started from the first run's log:

```lean
theorem forkE_dist (C : CostModel) {nR nB TA k : ℕ} (hnR : 0 < nR) (hTA : TA + 1 < 2 ^ w)
    {A : Stmt AdvIdx w} (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    {s : State w} (hs : ∀ b < nB, s.bufs b = #[])
    (f : Word w → State w → ℝ≥0∞) (hf : ∀ v, (Footprint.above nR nB).Blind (f v)) :
    wp tapeSpec uniformImpl C (forkE nR nB TA A) s () (fun r _ => f (r.1.regs (nR + 6)) r.1) =
      wp (advSpec k) (logIdeal TA) C A s ((), fun _ => []) (fun r₁ L =>
        wp (advSpec k) replayImpl C A s (replayOf L.2) (fun r₂ _ => f (r₁.1.regs 0) r₂.1)) := by
```

The results are:

- `logH_implements`, `replayH_implements`: the two handlers implement `logIdeal TA` and `replayImpl`.
- `forkE_bound` and `forkE_spec`: worst-case time `forkTime`, linear in `A`'s time bound, and the extractor's `ProbTriple` against the uniform tape, from `ProbTriple.subst` applied to both runs. `toyA_contract` shows the contract is satisfiable (by the toy adversary below), and `toyA_forkE_spec` instantiates `forkE_spec` on it.
- `forkE_dist`, **the law of the extractor**: for every observable of the first run's output and the final state (blind to the extractor's footprint), the extractor's expectation equals the two-stage experiment, `A` against `logIdeal TA`, then `A` again from the same start against `replayImpl` started at the first run's log. It is an equality, from two applications of `Implements.coupled`.
- `toyA_fork_collision`: on a toy adversary whose output is `H(c) ⊕ H(input)` with the input hashed last, the two outputs agree with probability exactly `2^-8`. The extractor `noForkE` that runs `A` once and copies its output gets probability one (`noForkE_toyA_agree`), so `forkE`'s law differs from that of this copy-once extractor. The statistic alone does not separate rewinding from non-rewinding code (two fresh tape draws also agree with probability `2^-8`); the statement that the second run is a fork with a fresh answer at the fork point is `forkE_dist`.
- `forkE_runs`, `forkE_forks`: support facts. Every terminating run consists of two runs of `A` from the same start, and for every hash query of the first run the second asks the same question after the same prefix. They also hold for a non-rewinding extractor; the distributional content is `forkE_dist`.

Restrictions of the example: the `hash` port is a fresh-answer port (the general forking lemma's answer sequence, stateless and not argument-consistent), not a random oracle; the fork point is the last hash query, not an index chosen by the adversary; the adversary's buffers must be empty at the start, since the rewind frees them (resizes them to length 0) rather than restoring their contents; the first run contributes a single word (register `0`, saved in `nR + 6`), its other registers are restored and its buffers freed, and the observable is blind to the extractor's logs, so a fork answer is visible only through what the adversary writes to register `0`; and `hTA : TA + 1 < 2 ^ w` keeps the replay cursors from wrapping, and keeps the log length `TA` a word; it is stated on the time bound `TA` in cost units because `TA` is also the log length, a sufficient condition (only the call count plus one must fit in a word) that is harmless at `w = 64`.

## What Is Proved

No module of the `Caliper` and `CaliperExamples` libraries contains `sorry`.
[CaliperTest/Axioms.lean](../CaliperTest/Axioms.lean), built by `lake build CaliperTest`, prints the axioms of the headline theorems of every module, and its `#audit_axioms` command scans every theorem and definition declared in a `Caliper.*` or `CaliperExamples.*` module and fails the build if any depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` included) or if those modules declare an `axiom`.
CI builds it with `--wfail`, so a `sorry` warning fails the build too, and builds the bridge's audit the same way.

Two results of the old tape layer were removed without a counterpart, deliberately; see [Randomness](06-randomness.md#what-the-migration-removed): `ProbTriple.of_forall_triple` (a fixed-tape triple for every tape gives a probabilistic triple) and `ProbTriple.of_countable_cases`.
The old measure semantics and its adequacy theorems are gone with the measure: the transcript sum is the semantics.

## Limitations and Open Questions

### Not yet implemented

- the worst-case-over-answers judgment `UTriple` with `ProbTriple.of_uniform`, and a bridge from fixed-tape triples for every tape to the uniform world (the old `of_forall_triple`);
- further instances: a concrete group, the generic group model, keyed AES, an ideal cipher, an eager random oracle with an initial-distribution judgment and the lazy/eager equivalence;
- a forking extractor over a lazily sampled random oracle with argument-consistent replay, an adversary-chosen fork index, a forking-lemma success bound, and adversaries that keep input in buffers across the rewind;
- a theorem or example lifting generic `[HasTape ι]` code through an `Embed` whose port map is constantly `HasTape.tape`.

### Out of scope

- No backend consumes oracle calls: the RV64 lowering rejects `query` with an explicit error. The [Compilation Contract](04-compilation.md#oracle-calls) prices a call at one unit and makes no claim about its real cost; a concrete oracle is charged by linking Caliper code in for it, and ideal ports have no lowering at all.
- There is no relational or game-hop logic (identical-until-bad, real hash versus random oracle).
- Caliper itself does not depend on VCVio. The connection is the separate package [bridges/vcvio](../bridges/vcvio/README.md): adequacy of the transcript semantics against VCVio's `simulateQ`, query bounds, `mapO` as `liftComp`, linking as substitution, and the tape as `$ᵗ BitVec w`.

### Semantic choices to keep in mind

- `ProbTriple` quantifies over every initial hidden state, so an eager random oracle whose state is the sampled function gets worst-case semantics.
- Aborts count as faults in the almost-sure conjunct.
- `D` and `M` exclude oracle-held state, and a call costs 1 whatever the oracle computes.
- Hidden states live in universe 0.

## Files

| File | Contents |
|---|---|
| [Core.lean](../Caliper/Core.lean) | `OSpec`, `Stmt ι w`, `query`, `mapO`, `WellArity`, `TapeOp`/`tapeSpec`/`HasTape`, `CostModel`, `Query`/`Transcript`, `Exec S C` and its metatheory, `DImpl`, `replay`, the interpreter `run` |
| [Tape.lean](../Caliper/Tape.lean) | Fixed tapes `tapeD`, replay locality, `Exec.rand`, query-free transfer |
| [Impl.lean](../Caliper/Impl.lean) | `Impl`, `Lossless`, `comap`/`sum`, `trace`, `trace_append`, `trace_toImpl`, `kraft` |
| [WP.lean](../Caliper/WP.lean) | `res`, `wpT`/`wp`, Kraft, `wpT_seq`, branching, `wp_query`, `wpT_withCostModel`, `runTimePMF` |
| [ProbTriple.lean](../Caliper/ProbTriple.lean) | `ProbTriple`, `ProbTripleE` and their rules, `of_triple`, `of_tripleD` |
| [Triple.lean](../Caliper/Triple.lean) | `Triple` (query-free code) and `TripleD` (deterministic implementations) |
| [Loop.lean](../Caliper/Loop.lean) | `wp_while`, truncation, the Park rule `ProbTripleE.whileNZ`, `whileNZ_measure`, `whileNZ_geom` |
| [Uniform.lean](../Caliper/Uniform.lean) | `uniformPMF`, `uniformImpl`, `uniformCursor`, `trace_uniform`, `wp_rand`, `ProbTriple.rand` |
| [Lift.lean](../Caliper/Lift.lean) | `Embed`, `trace_map`, `wp_embed`, `ProbTriple.lift`, `TripleD.lift`, `ProbTriple.abstract` |
| [RO.lean](../CaliperExamples/RO.lean) | `roSpec`, `lazyRO`, `realHash`, `lazyROD` and their specs |
| [Geometric.lean](../Caliper/Geometric.lean), [Retry.lean](../Caliper/Retry.lean) | `retryZero`: Park-rule spec, exact geometric law, fixed-tape runs |
| [Count.lean](../Caliper/Count.lean) | Query counts and expected call counts from a time bound |
| [Link.lean](../Caliper/Link.lean) | Handlers, `subst`/`link`, footprints, `HandlerSafe`, `Implements`, the coupling, `ProbTriple.subst`/`link`, `Impl.record`, `Stmt.AdvContract` |
| [CaliperExamples/ROReuse.lean](../CaliperExamples/ROReuse.lean) | Reuse across oracle worlds: `game_spec`, its parametric and three-oracle variants |
| [CaliperExamples/Linking.lean](../CaliperExamples/Linking.lean) | `ProbTriple.link` end to end through `Implements.sum_pass` |
| [CaliperExamples/Rewind.lean](../CaliperExamples/Rewind.lean) | The forking extractor around arbitrary adversary code: bounds, spec, the law `forkE_dist`, `toyA_fork_collision` |
| [CaliperTest/Axioms.lean](../CaliperTest/Axioms.lean) | Axiom audit of every theorem and definition |
