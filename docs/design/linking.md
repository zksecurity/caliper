# Linking: Caliper code as an oracle implementation

The design of record for linking in the oracle machine. Status: implemented (see
"Implementation status" below), apart from the items listed there as not done. It follows
owner decision D3: adversaries are Caliper code (with oracle calls), and extractors,
simulators and reductions are Caliper programs. Such a program runs adversary code, answers
the adversary's oracle calls with its own code, and rewinds the adversary by running it
again.

It assumes the migrated core (D1, D2, D4):
- `Caliper.Stmt ι w` with `query`;
- `Exec S C` with `C : CostModel`, where every call costs exactly `1`;
- `Impl`, `trace`, `wpT`/`wp`, `ProbTriple`, `Embed`;
- `Stmt.unroll` and `wpT_whileNZ_eq_iSup_unroll`.

Every name below lives in `namespace Caliper`.

It synthesizes the two panel designs `oracle-design/panel2/L1-macro` and `L2-abi`. Both
sketches compiled against the `CaliperOracle` prototype (since folded into Caliper's core,
and no longer a library), L1 with 5 planned `sorry`s and L2 with 4. Names in §7–§8 that are
marked deferred or sketched are plans, not declarations of the code. From L1 it takes:
- the syntax;
- the separation discipline;
- the run-level simulation (proved in its sketch);
- the implementation relation;
- the linking theorem's shape;
- the forking extractor.

From L2 it takes:
- the two-sided expectation simulation (`Coupled`), so that the hard lemma is a single
  induction;
- replay determinism (`Exec.agree_of_answers`, proved in its sketch);
- the interpreter demo.

It also fixes the gaps in L1's extractor plan (§6.6). §8 lists what was left out and why.


## Implementation status

Implemented, sorry-free, in `Caliper/Link.lean` (§1–§5) and `CaliperExamples/Rewind.lean` (§6), both
covered by the axiom audit (`CaliperTest/Axioms.lean`):

- **Syntax and laws:** `Handler`, `Handler.pass`/`sum`, `Stmt.subst`, `Stmt.link`, `subst_pass`,
  `subst_mapO`, `subst_subst`, `link_mapO_inl`/`inr`, `subst_unroll`, and `subst_of_queryFree`.
- **Separation:** `Footprint`, `Footprint.above`, `AgreeOff`/`AgreeOn`, and `Stmt.Avoids` with its
  `Decidable` instance.
- **Run level:** `CallSite`, `HandlerSafe`, `Exec.transfer` (oracle-free code is blind to the
  footprint), `Exec.subst_sim`, `Stmt.Bound`, `Stmt.Bound.subst`, `Stmt.ResizeFree`. The tracking
  form `Exec.subst_sim_track` carries a ghost of the handler state along the abstract
  transcript (`HandlerTracks`, `Steps`). `HandlerTracks.of_dist` derives that ghost from the
  per-call equation when the outer oracle is stateless and gives every run positive weight,
  which is the case for the uniform tape.
- **Implementation and the hard lemma:** `Impl.callExp` (an `expect` over one answer),
  `Implements`, `Implements.pass`, the `Coupled` algebra, `LinkRel`, and `Implements.coupled`,
  proved by one induction. The leaf case goes through `Exec.transfer` after renaming the leaf
  through `Stmt Empty w`.
- **Linking theorems:** `ProbTriple.subst'`, `ProbTriple.subst` and `ProbTriple.link`, in
  full generality. These cover randomized handlers and handlers that call the outer oracles.
- **Logs:** `ansLog`, `Impl.record`, `trace_record` and `wpT_record`. `trace_record` assumes
  that the initial log fits its capacity; without that assumption the statement in §3.4 is
  false at `τ = []`.
- **Adversary contract:** `Stmt.AdvContract`, `AdvContract.probTriple` and
  `AdvContract.probTriple_record`. See the deviations below.
- **Replay determinism:** `Exec.next_query_eq`, `Exec.agree_of_answers`, and
  `Exec.lt_length_of_take_eq` (a run cannot stop where a run sharing its prefix continues).
- **The example** (`CaliperExamples/Rewind.lean`): `logH`, `replayH`, `replayImpl`, `logH_implements`,
  `replayH_implements`, `setupF`/`midF`/`forkE`, `forkE_bound`, `forkE_spec` (the extractor's
  `ProbTriple`), `forkE_dist` (the exact law of the extractor as the two-run experiment),
  `toyA_fork_collision` (on a toy adversary the two outputs agree with probability exactly
  `2^-8`, against probability one for the non-rewinding `noForkE`, `noForkE_toyA_agree`),
  `replay_fork_point`, `forkE_runs`, `forkE_forks` (support facts), and `decide` runs on a
  toy adversary.
- **Sum worlds:** `Implements.sum_pass` and one instance of `ProbTriple.link`
  (`CaliperExamples/Linking.lean`).

Deviations from the text below:

- **The contract adds almost-sure termination.** An adversary's contract is `AdvContract`:
  a worst-case `Bound` plus almost-sure termination with postcondition against every lossless
  oracle. `Bound` alone says nothing about divergence, and the extractor's `ProbTriple` needs
  the rewound run to terminate against `replayImpl`.
- **The rewind's memory is bounded, not computed.** `forkE_bound` bounds the rewind's memory by
  `0` instead of computing it exactly with `Exec.liveMem_eq`. The bounds are therefore net
  `2·TA + 2·DA` (instead of `2·TA + DA`) and peak `2·TA + max MA 0 + max DA 0`.
- **One logging handler serves both oracles.** `logH` is a single definition, indexed by
  `logBuf`.
- **Simpler cursor arithmetic.** `replayImpl` and `replayStep` use `List.getD`, which avoids
  dependent `if`s. `replayInv` bounds each cursor by its log's fill, not by
  `max size 1`.
- **The fork relation is also proved on real extractor runs, as a support fact.**
  `forkE_runs` and `forkE_forks` hold on terminating runs of the extractor code itself, and
  `replay_fork_point` at every hash query of the first run. They do not separate `forkE` from
  a non-rewinding extractor (the replay relation accepts the first run's own answer at the
  fork); the separating statements are `forkE_dist` and `toyA_fork_collision`.
- **`Implements.sum_pass` is stated over a stateless outer world** (`I : Impl ι Unit w`), from
  an implementation of `J` alone with abstraction `fun s _ => β s`, instead of the `comap`
  form of §3.3: a right call of `I.sum J` leaves the left state alone, while the expansion
  may call the outer oracles, so the outer state must be trivial.
- **`forkE_dist` reads the replay start off the record's log** (`replayOf L.2`, equal to
  `replayStart τ₁` along the support) and takes an observable `f v s'` of the first output
  and the final state, blind to the footprint.
- **The example's hash oracle is a fresh-answer oracle**, the general forking lemma's answer
  sequence (stateless, not argument-consistent), not a random oracle. The fork point is the
  last hash query, and the adversary's buffers must be empty at the start (the rewind
  frees them, resizing each to length 0).
- **Length-only memory.** The memory model has no capacities (`memResize`/`memResizeI` replace
  alloc, free, push and pop). Each log is a buffer resized once to length `TA`, with a fill
  register (`fillReg`: `nR + 3` for coins, `nR + 5` for hashes); `logH` stores the answer at
  the fill index and increments it, so the store faults exactly when the log is full, which
  is where `Impl.record` aborts. `replayH` compares its cursors with the fills instead of
  reading `memLen`, so it needs one scratch register (`nR + 4`). `logH_implements` takes
  `TA < 2 ^ w` so that the fill increment cannot wrap. L1's capacity-free condition is
  `Stmt.ResizeFree` (no resize, so every buffer keeps its length: `Exec.size_eq_of_resizeFree`).
  The excerpts in §6 follow this model.
- **No `0 < nR` hypothesis on the bound and the spec.** Only `forkE_runs` and `forkE_forks`,
  which read the first output from register `0`, assume `0 < nR`.
- **The example's file name.** The example lives in `CaliperExamples/Rewind.lean`, not
  `CaliperExamples/Fork.lean`.

Not done (open, no `sorry` anywhere):

- A forking-lemma success bound, an adversary-chosen fork index, a random-oracle (lazy,
  argument-consistent) version of the example, and restoring adversary buffers across the
  rewind.
- Everything deferred in §8.

---

## 0. Decisions

| Question | Decision |
|---|---|
| Primitive | Full substitution `Stmt.subst (h : Handler ι κ w) : Stmt κ w → Stmt ι w`. `Stmt.link` (keep the `ι` oracles) is the case `Handler.sum Handler.pass h`. |
| Calling convention | Macro handlers `κ → List Reg → List Reg → Stmt ι w`, expanded at each call site from its `dsts` and `args`. No moves are charged. A fixed ABI is a derived handler (§1.4), not the primitive. |
| Separation | `Footprint` (handler-private registers and buffers). The linked code satisfies `Stmt.Avoids F`, which is decidable and covers reads and writes. The handler's side is `HandlerSafe.writes`/`touches` per call site. |
| What "implements" means | A functional abstraction `α : State w → σ → ρ` (handler-private machine state and `I`'s hidden state to `J`'s hidden state), plus an exact per-call pushforward equation stated with `wp` of the handler code, plus sure per-call facts: worst-case time `K`, net memory `0`, peak `≤ Mh`. |
| Linking theorem | `ProbTriple.subst`: time `K · T`, net `D`, peak `M + Mh`. The sharp form is `T + (K-1)·N`, with `N` the expected number of calls. |
| Hard lemma | One statement, `Implements.coupled`: a `Coupled` (two-sided) simulation along `LinkRel`, proved by one induction on `c`. |
| Fixed-size logs | One generic ghost, `Impl.record J q`: `J` plus a per-oracle answer log that aborts when full. Its trace law is exact (`trace_record`), which gives both the budget and the logged contents. |
| Adversaries | Code `A : Stmt κ w` used through `A.Avoids`, `A.WellArity` and a worst-case `A.Bound` over every answer (time, net, peak). An extractor is a Lean function `Stmt κ w → Stmt ι w`. |
| Rewinding | Run `A` again from the restored start state. Its coin oracle goes to a replaying handler and its hash oracle to a handler that replays answers before the fork and answers freshly from then on. Replay determinism comes from `Exec.coherent`. |
| Memory (D2 versus D3) | Oracles stay magic. Handler code is counted: per-call scratch is `Mh`, and persistent handler buffers (logs, tables) are acquired (resized) by the extractor's own code, so they appear in its `D` and `M`. |

---

## 1. Syntax

### 1.1 Handlers, substitution, linking

```lean
/-- A macro handler: code over `ι` for each call site of a `κ` oracle, generated from the
call's destination and argument registers. -/
abbrev Handler (ι κ : Type) (w : ℕ) := κ → List Reg → List Reg → Stmt ι w

def Handler.pass : Handler ι ι w := fun o dsts args => .query o dsts args
def Handler.sum (h₁ : Handler μ ι w) (h₂ : Handler μ κ w) : Handler μ (ι ⊕ κ) w
  | .inl o => h₁ o
  | .inr o => h₂ o

/-- Replace every call site `dsts ← o(args)` by `h o dsts args`; homomorphic elsewhere. -/
def Stmt.subst (h : Handler ι κ w) : Stmt κ w → Stmt ι w
/-- Substitute handler code for the `κ` oracles, keep the `ι` oracles. -/
def Stmt.link (h : Handler ι κ w) (c : Stmt (ι ⊕ κ) w) : Stmt ι w :=
  c.subst (Handler.sum Handler.pass h)
```

The laws are one-line inductions (all proved in the L1 sketch):

```lean
@[simp] theorem Stmt.subst_query : (Stmt.query o dsts args).subst h = h o dsts args
@[simp] theorem Stmt.subst_pass (c : Stmt ι w) : c.subst Handler.pass = c
theorem Stmt.subst_mapO (e : ι → κ) (h : Handler μ κ w) (c : Stmt ι w) :
    (c.mapO e).subst h = c.subst (fun o => h (e o))
theorem Stmt.subst_subst (h₁ : Handler κ μ w) (h₂ : Handler ι κ w) (c : Stmt μ w) :
    (c.subst h₁).subst h₂ = c.subst (fun o dsts args => (h₁ o dsts args).subst h₂)
@[simp] theorem Stmt.link_mapO_inl (h : Handler ι κ w) (c : Stmt ι w) : (c.mapO Sum.inl).link h = c
theorem Stmt.link_mapO_inr (h : Handler ι κ w) (c : Stmt κ w) : (c.mapO Sum.inr).link h = c.subst h
-- new, for the loop case (induction on n; `stuck` has no call):
theorem Stmt.subst_unroll (h : Handler ι κ w) (g b : Stmt κ w) (r : Reg) (n : ℕ) :
    (Stmt.unroll g r b n).subst h = Stmt.unroll (g.subst h) r (b.subst h) n
```

The reasons for making `subst` the primitive:
- most uses in D3 handle every oracle of the adversary (`forkE : Stmt AdvIdx w → Stmt TapeOp w`);
- `link` is one instance of it;
- associativity (`subst_subst`) is what nested reductions need;
- `subst_mapO` lets code lifted with `Embed`/`mapO` be linked afterwards with no new lemma.

### 1.2 Call sites

```lean
/-- A call site of the linked code: well-shaped for `SJ`, naming no handler-private
register. `Stmt.WellArity` and `Stmt.Avoids` give it at every call site. -/
def CallSite (F : Footprint) (SJ : OSpec κ) (k : κ) (dsts args : List Reg) : Prop :=
  args.length = SJ.dom k ∧ dsts.length = SJ.cod k ∧ dsts.Nodup ∧
    (∀ r ∈ dsts, ¬ F.reg r) ∧ ∀ r ∈ args, ¬ F.reg r
```

Every handler obligation is quantified over `CallSite`s only. A handler such as
`fun _ dsts _ => … (dsts.headD 0) …` never has to make sense on an ill-shaped site.

Aliasing (`[r] ← k([r])`) is not a soundness issue. The obligations hold for aliased sites
too, so a handler that writes an answer before it reads its last argument simply cannot be
proved correct. Handlers that read arguments copy them into private scratch first.

### 1.3 Why macros rather than a fixed ABI

L2 made a fixed ABI the primitive: argument and result slot registers, one closed handler
statement per oracle, and `marshal ;; h k ;; unmarshal` at each call. This design does not,
for four reasons:
- The macro form is strictly more general, since an ABI handler is a macro (§1.4).
- The ABI drags `Fits`/width, the marshalling frame lemmas and three windows of register
  regions into the hard lemma's call case.
- The moves are a real cost with no proof benefit for the handlers we need: coin and hash
  handlers with one answer word and no arguments read.
- The L1 sketch already proved the macro call case (`wp_subst_query_le`) in about 30 lines.

### 1.4 ABI handlers, derived (later; not needed for §6)

```lean
def Handler.ofABI (base width : ℕ) (body : κ → Stmt ι w) : Handler ι κ w :=
  fun k dsts args => Stmt.marshal base args ;; body k ;; Stmt.unmarshal (base + width) dsts
```

Planned lemma `Implements.ofABI`: a closed per-oracle obligation on `body k`, stated on the
slot registers, implies `Implements` for `Handler.ofABI base width body`, with
`K = K_body + (dom + cod) · C.mov`. This is the route for large handlers (a random oracle
in buffers with a scan loop), where a call-site-independent proof is worth the moves.

---

## 2. Separation

```lean
structure Footprint where
  reg : Reg → Prop        -- handler-private registers
  buf : BufId → Prop      -- handler-private buffers
/-- The standard layout: linked code lives below `nR`/`nB`, handlers at and above. -/
def Footprint.above (nR nB : ℕ) : Footprint := ⟨(nR ≤ ·), (nB ≤ ·)⟩

/-- Agree on every non-private register and on every non-private buffer's contents (hence length). -/
def Footprint.AgreeOff (F : Footprint) (s s' : State w) : Prop
/-- Agree on the private part. -/
def Footprint.AgreeOn (F : Footprint) (s s' : State w) : Prop

/-- No register or buffer that `c` names is private: reads, writes, call-site lists and
dead code alike. Decidable for decidable footprints. -/
def Stmt.Avoids (F : Footprint) : Stmt ι w → Prop
instance [DecidablePred F.reg] [DecidablePred F.buf] (c : Stmt ι w) : Decidable (c.Avoids F)
```

Linked code must not even read handler state. The abstract run, in which nothing writes the
private part, starts from a state that agrees with the concrete one only off the footprint.
`decide` checks `Avoids` on concrete code. Renaming (`Stmt.mapRegs`/`mapBufs`, needed to
relocate third-party adversary code) is deferred (§8).

---

## 3. What it means for handler code to implement an oracle

### 3.1 The sure half

```lean
structure HandlerSafe (S : OSpec ι) (C : CostModel) (SJ : OSpec κ) (h : Handler ι κ w)
    (F : Footprint) (Inv : State w → Prop) (K Mh : ℕ) : Prop where
  /-- The invariant reads only the private part. -/
  inv_local : ∀ s s', F.AgreeOn s s' → Inv s → Inv s'
  /-- Outside the footprint, the expansion writes only its destinations. -/
  writes : ∀ k dsts args, CallSite F SJ k dsts args →
    ∀ r, ¬ F.reg r → (h k dsts args).Writes r → r ∈ dsts
  /-- It touches only private buffers. -/
  touches : ∀ k dsts args, CallSite F SJ k dsts args →
    ∀ b, (h k dsts args).Touches b → F.buf b
  /-- Every terminating run from `Inv`, against every answer, keeps `Inv`, takes at most
  `K`, is memory-neutral and peaks at most `Mh`. -/
  safe : ∀ k dsts args, CallSite F SJ k dsts args → ∀ s τ s' t d p, Inv s →
    Exec S C (h k dsts args) s τ s' t d p → Inv s' ∧ t ≤ K ∧ d = 0 ∧ p ≤ Mh
```

This is L1's structure, with `Mh : ℕ` so that the `peak_nonneg` field disappears. For
loop-free handlers that never resize:
- `writes` and `touches` are `simp`/`decide`;
- `safe` follows from `Exec.time_le_staticTime_of_loopFree` together with
  `Exec.net_eq_zero_of_resizeFree` (for `Stmt.ResizeFree`, the length-only form of the L1
  sketch's capacity-free condition).

### 3.2 The distributional half

```lean
/-- The expectation of `φ` over one well-shaped answer of `J` (the shape of `wpT_query`). -/
noncomputable def Impl.callExp (SJ : OSpec κ) (J : Impl κ ρ w) (k : κ) (x : List (Word w))
    (ρ₀ : ρ) (φ : List (Word w) → ρ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, ∑' ρ', J k x ρ₀ (some (a, ρ')) * ind (a.length = SJ.cod k) * φ a ρ'

/-- **`h` implements `(SJ, J)` in the world `(S, I)`** through the abstraction `α`. -/
structure Implements (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (SJ : OSpec κ)
    (J : Impl κ ρ w) (h : Handler ι κ w) (F : Footprint) (α : State w → σ → ρ)
    (Inv : State w → Prop) (K Mh : ℕ) : Prop extends HandlerSafe S C SJ h F Inv K Mh where
  /-- The abstraction reads only the private part of the machine (and `I`'s state). -/
  α_local : ∀ σ₀ s s', F.AgreeOn s s' → α s σ₀ = α s' σ₀
  /-- **The per-call equation.** At every call site, from every `Inv` state, the law of
  (the words the expansion leaves in `dsts`, the abstraction afterwards) is one step of `J`
  from the abstraction before. -/
  dist : ∀ k dsts args, CallSite F SJ k dsts args → ∀ s σ₀, Inv s →
    ∀ φ : List (Word w) → ρ → ℝ≥0∞,
      wp S I C (h k dsts args) s σ₀ (fun r σ' => φ (dsts.map r.1.regs) (α r.1 σ')) =
        J.callExp SJ k (args.map s.regs) (α s σ₀) φ
```

How to read it:

- **Randomized handlers, and handlers that call the outer oracles.** The equation is a `wp`
  of the handler code in the world `I`, so handler code may call any `ι` oracle:
  - the tape: a handler that draws fresh coins;
  - the extractor's own RO: a log-and-forward handler.

  `α` may read `I`'s hidden state. For forwarding, `α s (u, T) = T`.
- **Exactness.** Both sides are sub-distributions, and the equation is an equality: the
  handler's faults and divergence must equal `J`'s aborts exactly. This is what transfers
  the almost-sure conjunct. Log-full faults are matched by `Impl.record` (§3.4). Forgetting
  the budget makes `Implements` unprovable, never unsound.
- **The frame is free.** The equation constrains only `dsts` and `α`. Everything outside the
  footprint follows from `writes`/`touches` together with `Exec.frame_reg`/`frame_buf`
  (`HandlerSafe.agreeOff_call`, proved in the L1 sketch). The right-hand side
  depends only on the argument words and `α s σ₀`, so a handler cannot usefully read caller
  registers other than its arguments.
- **A function rather than a relation.** A functional `α` (pushforward) covers decoding
  buffers to a table, forwarding, replaying from a log and passing through. It keeps the
  call case of the hard lemma one rewrite with `dist`. A relational `Rel` with an ideal copy
  of `σ` (L2) is not needed: shared-state worlds are handled by choosing the abstract `J`
  (§3.3).

### 3.3 Instances proved once

```lean
/-- Calls implement themselves. -/
theorem Implements.pass (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (F : Footprint) :
    Implements S I C S I Handler.pass F (fun _ σ₀ => σ₀) (fun _ => True) 1 0      -- proved (L1)

/-- Pass `ι` through and handle `κ` by `h`. `h` implements the right half of the sum world:
`J` on the right component, `I`'s state left alone in law. -/
theorem Implements.sum_pass {β : State w → ρ}
    (hJ : Implements S I C SJ ((I.sum J).comap Sum.inr) h F (fun s σ₀ => (σ₀, β s)) Inv K Mh)
    (hK : 1 ≤ K) :
    Implements S I C (S.sum SJ) (I.sum J) (Handler.sum Handler.pass h) F
      (fun s σ₀ => (σ₀, β s)) Inv K Mh
```

`sum_pass` covers the common case, where the handlers use oracles with no shared state, for
example the stateless tape `uniformImpl`. When a handler and the linked code share a stateful
outer oracle (both query the extractor's RO), use `subst` directly. The abstract world is then
a joint implementation of `S.sum SJ` on one table, and `α s σ₀` reads it from `σ₀`.

### 3.4 Bounded logs: `Impl.record`

A handler that logs into a buffer of fixed length `q` cannot implement an unbounded `J`. It
implements `J` together with a log that aborts when full. The same ghost records *what* was
answered, which the rewinding proof needs (§6.6).

```lean
/-- The answers of a transcript, per oracle, in order. -/
def ansLog [DecidableEq κ] (τ : Transcript κ w) : κ → List (List (Word w)) :=
  fun k => (τ.filter fun q => q.o = k).map (·.ans)

/-- `J` with a per-oracle answer log of capacity `q` in its hidden state: a call to `k` with
`q k` answers logged aborts. -/
noncomputable def Impl.record [DecidableEq κ] (J : Impl κ ρ w) (q : κ → ℕ) :
    Impl κ (ρ × (κ → List (List (Word w)))) w := fun k x st =>
  if (st.2 k).length < q k then
    (J k x st.1).map (Option.map fun p =>
      (p.1, (p.2, Function.update st.2 k (st.2 k ++ [p.1]))))
  else PMF.pure none

/-- Exact: the log is the initial log plus the transcript's answers, and the trace is
`J`'s, cut to the transcripts that fit. -/
theorem trace_record [DecidableEq κ] (J : Impl κ ρ w) (q : κ → ℕ) (ρ₀ ρ' : ρ)
    (L L' : κ → List (List (Word w))) (τ : Transcript κ w) :
    trace (J.record q) (ρ₀, L) τ (ρ', L') =
      trace J ρ₀ τ ρ' * ind (L' = (fun k => L k ++ ansLog τ k) ∧ ∀ k, (L' k).length ≤ q k)

theorem wpT_record [DecidableEq κ] (J : Impl κ ρ w) (q : κ → ℕ) (c : Stmt κ w) (s : State w)
    (ρ₀ : ρ) (L : κ → List (List (Word w))) (f : Transcript κ w → Outcome w → _ → ℝ≥0∞) :
    wpT SJ (J.record q) C c s (ρ₀, L) f =
      wpT SJ J C c s ρ₀ (fun τ r ρ' =>
        ind (∀ k, (L k ++ ansLog τ k).length ≤ q k) * f τ r (ρ', fun k => L k ++ ansLog τ k))
```

Proof of `trace_record`: induction on `τ`. The log only grows, so "every step was allowed"
is the same as "the final lengths are within `q`". `wpT_record` then follows from
`trace_record` by summing out the deterministic log component. When every terminating run
has at most `q k` calls to `k` (from a worst-case `Bound`: calls ≤ time), the indicator is
`1` on the support (`wpT_mono_support`/`wpT_congr`). This one lemma replaces L1's
`Impl.budget` and `ProbTriple.of_budget`.

---

## 4. The linking theorem

### 4.1 Run level (proved in the L1 sketch; port it)

```lean
/-- Every terminating run of `c.subst h` projects to a run of `c`, from any abstract start
agreeing off the footprint: same net memory, agreeing end state, `Inv` kept, time at most
`K - 1` more per call, peak at most `Mh` more. The abstract answers are what the handler
left in `dsts`. -/
theorem Exec.subst_sim (hh : HandlerSafe S C SJ h F Inv K Mh) {c : Stmt κ w}
    (hc : c.Avoids F) (hw : c.WellArity SJ) {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (he : Exec S C (c.subst h) s τ s' t d p) (hI : Inv s)
    {sa : State w} (hsa : F.AgreeOff sa s) :
    ∃ τa sa' ta pa, Exec SJ C c sa τa sa' ta d pa ∧ F.AgreeOff sa' s' ∧ Inv s' ∧
      t ≤ ta + (K - 1) * τa.length ∧ p ≤ pa + Mh

/-- Worst-case resources over every answer: the adversary's contract. -/
def Stmt.Bound (S : OSpec ι) (C : CostModel) (P : State w → Prop) (c : Stmt ι w)
    (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s τ s' t d p, P s → Exec S C c s τ s' t d p → t ≤ T ∧ d ≤ D ∧ p ≤ M

theorem Stmt.Bound.subst (hh : HandlerSafe S C SJ h F Inv K Mh) (hc : c.Avoids F)
    (hw : c.WellArity SJ) (hK : 1 ≤ K) (hB : c.Bound SJ C P T D M) :
    (c.subst h).Bound S C (fun s => Inv s ∧ P s) (K * T) D (M + Mh)
```

`Stmt.Bound` generalizes L1's `TimeBound` to the full resource triple. The proof of
`Bound.subst` is `subst_sim` from `sa = s`, together with `Exec.length_le_time`. It is the
form of an adversary's running-time assumption that holds against every implementation,
replaying ones included.

### 4.2 The vehicle: two-sided expectation simulation

```lean
/-- `E₁` and `E₂` are coupled along `R`: dominated observables have dominated
expectations, in both directions. -/
def Coupled (R : X → Y → Prop) (E₁ : (X → ℝ≥0∞) → ℝ≥0∞) (E₂ : (Y → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  (∀ f g, (∀ x y, R x y → f x ≤ g y) → E₁ f ≤ E₂ g) ∧
  (∀ f g, (∀ x y, R x y → g y ≤ f x) → E₂ g ≤ E₁ f)

theorem Coupled.eq   (h : Coupled R E₁ E₂) (hfg : ∀ x y, R x y → f x = g y) : E₁ f = E₂ g
theorem Coupled.mono (h : Coupled R E₁ E₂) (hR : ∀ x y, R x y → R' x y) : Coupled R' E₁ E₂
theorem Coupled.map  (h : Coupled R E₁ E₂) (hm : ∀ x y, R x y → R' (m₁ x) (m₂ y)) :
    Coupled R' (fun f => E₁ (f ∘ m₁)) (fun g => E₂ (g ∘ m₂))
theorem Coupled.bind (h : Coupled R E₁ E₂) (hK : ∀ x y, R x y → Coupled R' (K₁ x) (K₂ y)) :
    Coupled R' (fun f => E₁ fun x => K₁ x f) (fun g => E₂ fun y => K₂ y g)
theorem Coupled.iSup (h : ∀ n, Coupled R (E₁ n) (E₂ n)) :
    Coupled R (fun f => ⨆ n, E₁ n f) (fun g => ⨆ n, E₂ n g)
theorem Coupled.zero : Coupled R (fun _ => 0) (fun _ => 0)
```

Each is a few lines and needs no monotonicity. `eq`, `mono` and `symm` are proved in the L2
sketch.

### 4.3 The hard lemma

```lean
/-- A concrete outcome (with `I`'s state) and an abstract run (transcript, outcome, `J`'s
state) are related: the abstract state is the abstraction, agreement off the footprint,
`Inv`, time within `K - 1` per abstract call, equal net memory, peak within `Mh`. -/
def LinkRel (F : Footprint) (α : State w → σ → ρ) (Inv : State w → Prop) (K Mh : ℕ) :
    Outcome w × σ → Transcript κ w × Outcome w × ρ → Prop
  | (rc, σ'), (τa, ra, ρ') => ρ' = α rc.1 σ' ∧ F.AgreeOff ra.1 rc.1 ∧ Inv rc.1 ∧
      rc.2.1 ≤ ra.2.1 + (K - 1) * τa.length ∧ rc.2.2.1 = ra.2.2.1 ∧
      rc.2.2.2 ≤ ra.2.2.2 + Mh

/-- **The hard lemma.** From related starts, the linked code against `I` and the original
code against `J` are coupled along `LinkRel`. -/
theorem Implements.coupled (hI : Implements S I C SJ J h F α Inv K Mh) {c : Stmt κ w}
    (hc : c.Avoids F) (hw : c.WellArity SJ) {s sa : State w} (hsa : F.AgreeOff sa s)
    (hs : Inv s) (σ₀ : σ) :
    Coupled (LinkRel F α Inv K Mh)
      (fun f => wp S I C (c.subst h) s σ₀ (fun r σ' => f (r, σ')))
      (fun g => wpT SJ J C c sa (α s σ₀) (fun τ r ρ' => g (τ, r, ρ')))
```

**Proof plan.** Define the statement for one `c`, quantified over related starts:

```lean
def LinkGood (hI) (c : Stmt κ w) : Prop :=
  ∀ s sa σ₀, F.AgreeOff sa s → Inv s → Coupled (LinkRel F α Inv K Mh) (concrete c s σ₀) (abstract c sa (α s σ₀))
```

Prove closure lemmas, then induct on `c` using `Avoids` and `WellArity` at the leaves:

| Case | Argument |
|---|---|
| `skip`, `stuck` | Point evaluation, or both sides `0` (`Exec.not_stuck`, `wpT_eq_zero_of_not_exec`, `Coupled.zero`). `stuck` names buffer 0 but has no runs, so it needs no `Avoids`. |
| Basic instruction | Both sides are point evaluations (`wpT_of_exec_nil`). `Exec.subst_sim`'s leaf arguments, used in both directions (`AgreeOff` is symmetric), show that a run exists from `s` iff one exists from `sa`, with agreeing outcomes and equal `t`, `d`, `p`. `α_local` and `inv_local` hold because the private part is untouched. |
| `query k dsts args` | **The only place `Implements` is used.** Upper half: L1's `wp_subst_query_le`, already proved. `wpT_mono_support` and `safe` bound the observable on handler runs by `φ (dsts.map r.1.regs) (α r.1 σ')` with `φ a ρ' := g ([⟨k, args.map sa.regs, a⟩], (sa.setRegs dsts a, 1, 0, 0), ρ')`; then `dist`, then `wpT_query`. Lower half: the mirror image, with `dist` read right to left. |
| `a ;; b` | `wpT_seq` on both sides, then `Coupled.bind`. The continuation coupling is the induction hypothesis for `b` at the intermediate starts `(rc₁.1, ra₁.1, σ₁)` (related by `LinkRel`, with `ρ₁ = α rc₁.1 σ₁`), mapped through `seqOut` by `Coupled.map`. The arithmetic (`LinkRel.seqOut`: time slack is additive, net equal, peak `max`) is `omega`, as in `Exec.subst_sim`. |
| `ifNZ r a b` | `¬ F.reg r`, so `s.regs r = sa.regs r` and both sides take the same branch (`wpT_ifNZ_true`/`false`), then `Coupled.map` for the `C.branch` shift. |
| `whileNZ g r b` | From `LinkGood g`, `LinkGood b` and `¬ F.reg r`, get `∀ n, LinkGood (Stmt.unroll g r b n)` by induction on `n`. The base case is `stuck`; the step is `loopStep = g ;; ifNZ r (b ;; X) skip`, by the closure lemmas. Then rewrite both sides with `wpT_whileNZ_eq_iSup_unroll` (the concrete side after `Stmt.subst_unroll`) and apply `Coupled.iSup`. |

One induction proves both halves. This removes L1's duplicated `wp_subst_le`/`wp_subst_ge`.

### 4.4 The theorems

```lean
/-- **Linking, sharp time.** -/
theorem ProbTriple.subst' (hI : Implements S I C SJ J h F α Inv K Mh) {c : Stmt κ w}
    (hc : c.Avoids F) (hw : c.WellArity SJ) {P Q : State w → ρ → Prop}
    (hQ : ∀ s s' ρ₀, F.AgreeOff s s' → Q s ρ₀ → Q s' ρ₀) {T N : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple SJ J C P c Q T D M)
    (hN : ∀ s ρ₀, P s ρ₀ → wpT SJ J C c s ρ₀ (fun τ _ _ => (τ.length : ℝ≥0∞)) ≤ N) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (α s σ₀)) (c.subst h)
      (fun s σ₀ => Inv s ∧ Q s (α s σ₀)) (T + ((K - 1 : ℕ) : ℝ≥0∞) * N) D (M + Mh)

/-- **The linking theorem.** Every call costs 1 (D1), so the number of calls is at most the
time (`ProbTriple.expected_length_le`) and each call becomes at most `K`. -/
theorem ProbTriple.subst (hI : Implements S I C SJ J h F α Inv K Mh) (hK : 1 ≤ K)
    {c : Stmt κ w} (hc : c.Avoids F) (hw : c.WellArity SJ) {P Q : State w → ρ → Prop}
    (hQ : ∀ s s' ρ₀, F.AgreeOff s s' → Q s ρ₀ → Q s' ρ₀) {T : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple SJ J C P c Q T D M) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (α s σ₀)) (c.subst h)
      (fun s σ₀ => Inv s ∧ Q s (α s σ₀)) (K * T) D (M + Mh)

/-- Linking one half of a sum world (`hI` from `Implements.sum_pass`). -/
theorem ProbTriple.link {β : State w → ρ}
    (hI : Implements S I C (S.sum SJ) (I.sum J) (Handler.sum Handler.pass h) F
      (fun s σ₀ => (σ₀, β s)) Inv K Mh) (hK : 1 ≤ K)
    {c : Stmt (ι ⊕ κ) w} (hc : c.Avoids F) (hw : c.WellArity (S.sum SJ))
    {P Q : State w → σ × ρ → Prop} (hQ : ∀ s s' st, F.AgreeOff s s' → Q s st → Q s' st)
    {T : ℝ≥0∞} {D M : ℤ} (hA : ProbTriple (S.sum SJ) (I.sum J) C P c Q T D M) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (σ₀, β s)) (c.link h)
      (fun s σ₀ => Inv s ∧ Q s (σ₀, β s)) (K * T) D (M + Mh)
```

How each conclusion is obtained:
- **The a.s. conjunct.** `coupled.2` with the two good-event indicators. `hQ` moves `Q`
  across `AgreeOff`. Net memory is equal in `LinkRel`, and peak is within `Mh`.
- **Time.** `coupled.1` at the abstract observable `time + (K-1)·|τ|`, then `wpT_add` and
  `wpT_const_mul`. The L1 sketch derives `subst'`, `subst` and `link` from its two halves in
  about 40 lines.
- **Memory.** Net `D` is unchanged and the peak gains the handler's scratch `Mh`. Persistent
  handler buffers are acquired (resized) by the code around `c.subst h`, which pays for them (§6.5).
- **Equalities for state observables.** `(hI.coupled hc hw hsa hs σ₀).eq` gives them; the
  rewinding proof uses this (§6.6).

---

## 5. Adversaries as code, and rewinding

**The adversary contract.** An adversary is `A : Stmt κ_A w` and is used only through:
- `A.Avoids (Footprint.above nR nB)`, which is decidable;
- `A.WellArity S_A`, which is decidable;
- `A.Bound S_A C P_A T_A D_A M_A`, the worst case over every answer. It therefore holds
  against every handler an extractor links, the replaying ones included, and under D1 it
  bounds the calls by `T_A`;
- whatever success property the reduction needs, as a `wpT`/`ProbTriple` statement in the
  adversary's ideal world.

**Extractors.** An extractor, simulator or reduction is a Lean function
`Stmt κ_A w → Stmt ι_E w` built from:
- setup code;
- `A.subst h₁`;
- rewind code;
- `A.subst h₂`, and so on.

Its theorems are parametric in `A` and use only the contract. This replaces §9's `AdvModel`
and relay pattern, and §12's resumption-semantics item, in `oracles.md`.

**Rewinding is re-running.** The start state of `A`'s region is restored: its registers from
private copies, its buffers released. `A` then runs again with handlers that replay logged
coins and answers. "Same coins and same answers give the same run" is `Exec.coherent` in
these two forms (proved in the L2 sketch):

```lean
theorem Exec.next_query_eq (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂)
    (hj₁ : j < τ₁.length) (hj₂ : j < τ₂.length) (ht : τ₁.take j = τ₂.take j) :
    τ₁[j].o = τ₂[j].o ∧ τ₁[j].arg = τ₂[j].arg
theorem Exec.agree_of_answers (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂) :
    ∀ j (hj₁ : j < τ₁.length) (hj₂ : j < τ₂.length),
      (∀ i (hi₁ : i < τ₁.length) (hi₂ : i < τ₂.length), i < j → τ₁[i].ans = τ₂[i].ans) →
      τ₁.take j = τ₂.take j ∧ τ₁[j].o = τ₂[j].o ∧ τ₁[j].arg = τ₂[j].arg
```

Both runs of `A` start from the *same* state, so no `AgreeOff` version of coherence is
needed. The extractor restores `A`'s region exactly, and the linking lemma's free abstract
start absorbs the difference in the private part.

---

## 6. The example to implement: a forking extractor

The general forking setting (Bellare–Neven): the adversary has coins and receives fresh
uniform answers to its hash queries. RO consistency for a real RO adversary is a separate
wrapper (§8). The extractor runs `A`, rewinds it, and runs it again with the same coins and
the same answers to every hash query before the *last* one. The last hash query and every
later one get fresh answers.

### 6.1 Oracles, ideal worlds, layout

```lean
inductive AdvIdx | coin | hash deriving DecidableEq, Repr
def advSpec (k : ℕ) : OSpec AdvIdx := ⟨fun | .coin => 0 | .hash => k, fun _ => 1⟩
/-- Every coin and hash answer fresh and uniform. -/
noncomputable def advIdeal : Impl AdvIdx Unit w := fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())
```

Layout, with `F := Footprint.above nR nB` and `1 ≤ nR`:

| Owner | Registers | Buffers |
|---|---|---|
| Adversary | `0 … nR-1` (output in `0`) | `0 … nB-1` |
| Extractor and handlers | `nR` coin cursor, `nR+1` hash cursor, `nR+2` constant 1, `nR+3` coin-log fill, `nR+4` scratch, `nR+5` hash-log fill, `nR+6` first-run output, `nR+7+i` saved adversary register `i` | `nB` coin log, `nB+1` hash-answer log |

### 6.2 Handlers (world `tapeSpec`, `uniformImpl`)

```lean
/-- First run: a fresh tape word, stored into the oracle's log at its fill index, which then
advances. The store faults exactly when the log is full. -/
def logH (nR nB : ℕ) : Handler TapeOp AdvIdx w := fun k dsts _ =>
  Stmt.rand (dsts.headD 0) ;; .memStore (logBuf nB k) (fillReg nR k) (dsts.headD 0) ;;
    .bin .add (fillReg nR k) (fillReg nR k) (nR + 2)

/-- Second run: coins from the log while the cursor is below the coin fill, then fresh.
Hash answer `i` from the log while `i + 1 <` the hash fill, then fresh. Both cursors advance
only when replaying, so they stay `≤` the fills and never wrap. -/
def replayH (nR nB : ℕ) : Handler TapeOp AdvIdx w
  | .coin, dsts, _ =>
    .bin .ult (nR + 4) nR (nR + 3) ;;
      .ifNZ (nR + 4) (.memLoad (dsts.headD 0) nB nR ;; .bin .add nR nR (nR + 2))
        (Stmt.rand (dsts.headD 0))
  | .hash, dsts, _ =>
    .bin .add (nR + 4) (nR + 1) (nR + 2) ;; .bin .ult (nR + 4) (nR + 4) (nR + 5) ;;
      .ifNZ (nR + 4) (.memLoad (dsts.headD 0) (nB + 1) (nR + 1) ;; .bin .add (nR + 1) (nR + 1) (nR + 2))
        (Stmt.rand (dsts.headD 0))
```

This differs from L1's `replayH` in one place: the hash cursor advances only in the replay
branch. With L1's unconditional increment, the cursor wraps after `2^w` calls and replays
again. That breaks the per-call equation, which must hold from every `Inv` state and not
only on short runs.

### 6.3 The extractor

```lean
/-- Resize both logs to length `TA`, zero the cursors and fills, set the constant, save `A`'s registers. -/
def setupF (nR nB TA : ℕ) : Stmt TapeOp w
/-- Keep the first output, restore `A`'s registers, release `A`'s buffers. -/
def midF (nR nB : ℕ) : Stmt TapeOp w
/-- **The forking extractor**, a Lean function of the adversary's code. -/
def forkE (nR nB TA : ℕ) (A : Stmt AdvIdx w) : Stmt TapeOp w :=
  setupF nR nB TA ;; A.subst (logH nR nB) ;; midF nR nB ;; A.subst (replayH nR nB)
```

`setupF`/`midF` are straight-line code: `setupF` is two `memResizeI`, five `imm` and
`copyRegs`; `midF` is a `mov`, `copyRegs` and `freeBufs` (a `memResizeI b 0` per adversary
buffer).

### 6.4 The two abstract oracles

```lean
/-- Run 1's abstract oracle: fresh answers, logged per oracle, at most `TA` per oracle. -/
noncomputable abbrev logIdeal (TA : ℕ) := (advIdeal (w := w)).record (fun _ => TA)

structure ReplaySt (w : ℕ) where
  coins answers : List (Word w)
  iC iH : ℕ
/-- Run 2's abstract oracle: the Lean mirror of `replayH`. -/
noncomputable def replayImpl : Impl AdvIdx (ReplaySt w) w
  | .coin, _, st => if h : st.iC < st.coins.length
      then PMF.pure (some ([st.coins[st.iC]], { st with iC := st.iC + 1 }))
      else (uniformPMF w).map fun v => some ([v], st)
  | .hash, _, st => if h : st.iH + 1 < st.answers.length
      then PMF.pure (some ([st.answers[st.iH]], { st with iH := st.iH + 1 }))
      else (uniformPMF w).map fun v => some ([v], st)
def replayStart (L : AdvIdx → List (List (Word w))) : ReplaySt w :=
  ⟨(L .coin).map (·.headD 0), (L .hash).map (·.headD 0), 0, 0⟩
```

Implementation facts, each a `HandlerSafe` plus a `dist` proof over loop-free code
(`wp_seq`, `wp_query`/`wp_rand`, `wp_of_exec_nil`, `wp_ifNZ_*`):

```lean
/-- The logs as the record's answer log: the first `fill` entries of each log buffer. -/
def logView (nR nB : ℕ) (s : State w) : AdvIdx → List (List (Word w)) :=
  fun k => ((s.bufs (logBuf nB k)).toList.take (s.regs (fillReg nR k)).toNat).map ([·])

/-- Run 1's invariant: both logs of length `TA` with their fills within it, plus the
extractor state that `midF` and run 2 read (cursors, the constant, `A`'s saved start
registers `s₀`). `logH` writes none of the latter, but they must be in `Inv`: `Coupled.eq`
needs the continuation to depend only on related data. -/
def logInv (nR nB TA : ℕ) (s₀ s : State w) : Prop :=
  (∀ k, (s.bufs (logBuf nB k)).size = TA ∧ (s.regs (fillReg nR k)).toNat ≤ TA) ∧
    s.regs nR = 0 ∧ s.regs (nR + 1) = 0 ∧ s.regs (nR + 2) = 1 ∧
    ∀ i < nR, s.regs (nR + 7 + i) = s₀.regs i

theorem logH_implements (C : CostModel) (nR nB TA k : ℕ) (hTA : TA < 2 ^ w) (s₀ : State w) :
    Implements tapeSpec uniformImpl C (advSpec k) (logIdeal TA) (logH nR nB)
      (Footprint.above nR nB) (fun s _ => ((), logView nR nB s)) (logInv nR nB TA s₀)
      (1 + C.memStore + C.bin .add) 0

/-- The replay state seen in the extractor's buffers and registers: the logs are the first
`fill` entries of the log buffers. -/
def replayView (nR nB : ℕ) (s : State w) : ReplaySt w :=
  ⟨(s.bufs nB).toList.take (s.regs (nR + 3)).toNat,
    (s.bufs (nB + 1)).toList.take (s.regs (nR + 5)).toNat, (s.regs nR).toNat,
    (s.regs (nR + 1)).toNat⟩

def replayInv (nR nB TA : ℕ) (s : State w) : Prop :=
  s.regs (nR + 2) = 1 ∧ (s.regs (nR + 3)).toNat ≤ TA ∧ (s.regs (nR + 5)).toNat ≤ TA ∧
    (s.regs (nR + 3)).toNat ≤ (s.bufs nB).size ∧
    (s.regs (nR + 5)).toNat ≤ (s.bufs (nB + 1)).size ∧
    (s.regs nR).toNat ≤ (s.regs (nR + 3)).toNat ∧ (s.regs (nR + 1)).toNat ≤ (s.regs (nR + 5)).toNat

/-- Run 2's invariant with the first output kept in its register. -/
def replayInvV (nR nB TA : ℕ) (v₁ : Word w) (s : State w) : Prop :=
  replayInv nR nB TA s ∧ s.regs (nR + 6) = v₁

def replayK (C : CostModel) : ℕ :=
  C.bin .add + C.bin .ult + C.branch + (C.memLoad + C.bin .add + 1)

theorem replayH_implementsV (C : CostModel) (nR nB TA k : ℕ) (hTA : TA + 1 < 2 ^ w)
    (v₁ : Word w) :
    Implements tapeSpec uniformImpl C (advSpec k) replayImpl (replayH (w := w) nR nB)
      (Footprint.above nR nB) (fun s _ => replayView nR nB s) (replayInvV nR nB TA v₁)
      (replayK C) 0
```

How they are proved:
- **`logH`.** The store faults exactly when the fill has reached the log length `TA`, which
  is exactly when the record aborts. `TA < 2 ^ w` keeps the fill increment exact.
- **`replayH`.**
  - `hTA` makes `ult` and `+1` exact on the cursors and fills.
  - The invariant `replayInvV` carries the first-run output `v₁` in a private register, so the run-2
    observable `g (regs (nR+6)) (regs 0)` is a function of `LinkRel`-related data.
  - Both handlers draw their randomness from the outer tape, which makes them randomized
    handlers that call an outer oracle (requirement (a)).
  - The exact `replayInv` bound on the hash cursor is the implementer's choice; any bound
    that is preserved and keeps `+1` exact works.

### 6.5 Resource bound (Exec level, no probability)

```lean
def forkTime (C : CostModel) (nR nB TA : ℕ) : ℕ :=
  (setupF (w := w) nR nB TA).staticTime C + (1 + C.memStore + C.bin .add) * TA +
    (midF (w := w) nR nB).staticTime C + replayK C * TA

theorem forkE_bound {A : Stmt AdvIdx w} (hc : A.Avoids (Footprint.above nR nB))
    (hw : A.WellArity (advSpec k)) (hA : A.Bound (advSpec k) C (fun _ => True) TA DA MA) :
    (forkE nR nB TA A).Bound tapeSpec C (fun s => ∀ b < nB, s.bufs b = #[])
      (forkTime C nR nB TA) (2 * TA + DA) (2 * TA + MA)
```

This is the requested "`≤ 2·(T_A·K) + overhead`", with `K = max (1 + memStore + bin .add) (replayK C)`.
At `CostModel.unit` it is about `11·T_A` plus `O(nR + nB)`.

The time part is L1's proved `forkE_time`, via `Bound.subst`. For memory:
- setup resizes the two logs to `TA` words each, `2·TA` in all;
- run 1 adds `d₁`;
- `midF` releases exactly `A`'s buffers. That is `-d₁` by `Exec.liveMem_eq` on the projected
  run, since `A`'s buffers start empty;
- run 2 adds `d₂ ≤ DA`.

The peak follows in the same way, using `0 ≤ MA` from any run's `peak_nonneg`. This is
where the handler's persistent memory is accounted (D3) while the oracles stay free (D2).

### 6.6 The distributional statement and the fork point

```lean
/-- **The extractor is the two-run experiment on the adversary's own semantics.** -/
theorem forkE_dist (C : CostModel) {A : Stmt AdvIdx w} (hnR : 0 < nR)
    (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    (hA : A.Bound (advSpec k) C (fun _ => True) TA DA MA) (hTA : TA + 1 < 2 ^ w)
    {s : State w} (hs : ∀ b < nB, s.bufs b = #[])
    (g : Word w → Word w → ℝ≥0∞) :
    wp tapeSpec uniformImpl C (forkE nR nB TA A) s () (fun r _ => g (r.1.regs (nR + 6)) (r.1.regs 0)) =
      wpT (advSpec k) advIdeal C A s () (fun τ₁ r₁ _ =>
        wpT (advSpec k) replayImpl C A s (replayStart (ansLog τ₁)) (fun _ r₂ _ =>
          g (r₁.1.regs 0) (r₂.1.regs 0)))

/-- **The fork point**, on the abstract experiment: the second run sees the first run's coins
and every hash answer before the first run's last hash query, so it asks that query again. -/
theorem replay_fork_point {A : Stmt AdvIdx w} {s : State w}
    (e₁ : Exec (advSpec k) C A s τ₁ s₁ t₁ d₁ p₁) (e₂ : Exec (advSpec k) C A s τ₂ s₂ t₂ d₂ p₂)
    {st : ReplaySt w} (h₂ : trace replayImpl (replayStart (ansLog τ₁)) τ₂ st ≠ 0)
    {j : ℕ} (hj : j < τ₁.length) (hlast : τ₁[j].o = .hash ∧
      ∀ i (hi : i < τ₁.length), j < i → τ₁[i].o ≠ .hash) :
    ∃ hj₂ : j < τ₂.length, τ₂.take j = τ₁.take j ∧ τ₂[j].o = .hash ∧ τ₂[j].arg = τ₁[j].arg
```

**Proof plan for `forkE_dist`.** Unfold `wpT_seq` over the four parts, then:
1. **Setup.** `wp_of_exec_nil`. The state after `setupF` agrees with `s` off the footprint
   (`setupF` writes only private registers and buffers) and satisfies `logInv … s`, with
   empty logs.
2. **Run 1.** `(logH_implements …).coupled … |>.eq`. Its concrete continuation (`midF ;;`
   run 2) must be a function of `LinkRel`-related data: the abstract outcome (registers below
   `nR`) and the record state `logView`. Step 4 supplies this.
3. **Remove the record.** `wpT_record` turns `logIdeal TA` into `advIdeal` with
   `L = ansLog τ₁`. The indicator is `1` on terminating runs, by `hA` and
   `queries_le_length`/`Exec.length_le_time`.
4. **Rewind.** `midF` is deterministic (`wp_of_exec_nil`). Afterwards `A`'s registers and
   buffers equal `s`'s (`hs`, saved copies untouched by `logH`), the cursors are still `0`,
   and `regs (nR+6) = r₁.regs 0`. The state therefore agrees with `s` off the footprint and
   satisfies `replayInvV … (r₁.regs 0)`, with abstraction `replayStart (ansLog τ₁)`.
5. **Run 2.** `(replayH_implementsV … (r₁.regs 0)).coupled … |>.eq`, with the abstract start
   `sa := s`.

**Proof plan for `replay_fork_point`.** Induct on `i ≤ j` with `Exec.agree_of_answers`.
- *Below the fork.* For `i < j`, the prefixes agree, so the numbers of coin and hash queries
  before `i` agree. `replayImpl`'s cursors are then exactly those counts, which `trace`
  forces along `τ₂`. A coin at `i` is replayed (`iC < #coins`). A hash query at `i` is
  replayed, because `iH + 1 < #hash` holds while position `j` (a later hash query) is still
  ahead. So `τ₂[i].ans = τ₁[i].ans`.
- *At the fork.* `Exec.coherent` at the common prefix `τ₁.take j` forces `τ₂` to continue
  with the same question, since `τ₁` does.

**What L1's plan was missing, and how it is fixed here.**
- *Log contents.* L1 used `advIdeal.budget` with "the log lengths" as the abstraction. That
  forgets *what* was logged, so the second run's start state could not be tied to `τ₁`.
  `Impl.record` keeps the answers, and `trace_record` gives them exactly.
- *Private state read by the continuation.* Run 2's observable reads a private register
  (`nR + 6`), and `midF` reads the saved registers and cursors. Both are handled by putting
  their values in the handler invariants (`v₁` in `replayInvV`, `s₀` in `logInv`).
- *Cursor wrap.* The hash cursor is made saturating (§6.2).

### 6.7 Executable check

The extractor also gets an executable check, as in L2:
- a toy adversary `toyA : Stmt AdvIdx 8`: one coin `c`, `H(c)` twice, then `H(input)`, and
  output `H(c) xor H(input)`;
- `run tapeSpec CostModel.unit (tapeD tape) fuel (forkE 8 4 8 toyA) s₀ 0` with a fixed tape;
- `decide` (or `decide +kernel`) checks four things:
  - the static discipline (`Avoids`, `WellArity`, `forkE`'s `WellArity`);
  - the same fork question in both runs;
  - different answers at the fork;
  - both outputs, the number of extractor coins and the time.

Fix the expected values with `#eval` first.

---

## 7. Implementation plan

### 7.1 Files

| File | Contents | Source |
|---|---|---|
| `Caliper/Link.lean` (new; imports `Caliper.Loop`, `Caliper.Count`) | §1–§4: `Handler`, `subst`/`link` and their laws, `CallSite`, `Footprint`, `Avoids` (with a `Decidable` instance), `HandlerSafe`, `Exec.subst_sim`, `Stmt.Bound`, `Bound.subst`, `Exec.net_eq_zero_of_resizeFree`, `Impl.callExp`, `Implements`, `pass`, `sum_pass`, `Coupled`, `LinkRel`, `Implements.coupled`, `ProbTriple.subst'`/`subst`/`link`, `ansLog`, `Impl.record`, `trace_record`, `wpT_record`, `Exec.next_query_eq`, `Exec.agree_of_answers` | oracle the L1 sketch (namespace `Caliper`, `unitCalls C ↦ C`, `Mh : ℕ`), `Coupled` from L2, determinism from L2 |
| `CaliperExamples/Fork.lean` (new; imports `Caliper.Link`, `Caliper.Uniform`, `Caliper.Tape`) | §6: oracles, `advIdeal`, handlers, `setupF`/`midF`/`forkE`, `logH_implements`, `replayH_implements`, `forkE_bound`, `replayImpl`, `replayStart`, `forkE_dist`, `replay_fork_point`, and the `decide` demo | L1 sketch with the §6.2 and §6.6 fixes |
| Axiom audit (wherever the folded test file lives) | `#print axioms` for `Implements.coupled`, `ProbTriple.subst`, `forkE_bound`, `forkE_dist`, `replay_fork_point`: only `propext`, `Classical.choice`, `Quot.sound` | — |

### 7.2 Order and estimates (one person)

1. **The run-level layer:** syntax, laws, footprints, `Exec.subst_sim`, `Bound.subst`. This
   is already proved in the L1 sketch, so the port is mechanical. About 1 day.
2. **The `Coupled` algebra and `LinkGood` closure:** skip, stuck, seq, ifNZ, unroll, while.
   About 2 days.
3. **Leaf cases:** the basic instructions (both directions) and the call case, whose upper
   half is L1's `wp_subst_query_le`. That gives `Implements.coupled`, then
   `ProbTriple.subst'`/`subst`/`link`. About 2–3 days.
4. **`Impl.record`:** `trace_record`, `wpT_record`. About 1 day.
5. **`Implements.pass`** (proved) **and `sum_pass`.** About 1 day.
6. **`forkE` code and `forkE_bound`:** time is proved in L1; memory goes through
   `Exec.liveMem_eq`. Add the `decide` demo here. About 1–2 days.
7. **`logH_implements` and `replayH_implements`.** About 2–3 days; the cursor word
   arithmetic is the bulk.
8. **`replay_fork_point`.** About 1–2 days.
9. **`forkE_dist`.** About 3 days.

The total is about 3 weeks. Acceptance: everything above is sorry-free and the axiom audit
passes.

### 7.3 Where the difficulty is

- **`Implements.coupled`.** This is structural plumbing. The only new idea is the call
  case, and it is done.
- **The handlers' `dist` proofs.** These are the real cost. They are loop-free here; the
  first handler with a loop (an RO in buffers with a scan) will test whether the obligation
  is livable, and §1.4's ABI wrapper is the planned relief.
- **`forkE_dist`.** It is the longest proof: four phases, two nested `Coupled.eq`
  applications, `wpT_record`, and the state bookkeeping of the rewind.

---

## 8. Risks, limits, and what was left out

**Risks and limits of this design:**
1. **Worst-case `K` per call.** This excludes handlers whose cost is bounded only in
   expectation (rejection sampling). The extension replaces the time clause of `LinkRel` by
   a per-call pre-expectation, plus the tower property over `wpT_seq`.
2. **Constant `K`.** A linear-scan RO in buffers of length `q` costs `K = O(q)` per call,
   so `O(q·T)` in total. That is sound and matches L2's crude bound. The sharper
   `Σᵢ (a + b·|ρᵢ|)` needs L2's ghost meter and a `ProbTripleE` potential (deferred).
3. **Fixed log sizes.** Buffer-backed handlers implement only recorded or budgeted oracles,
   and the budget is removed by the adversary's worst-case call bound. An adversary with
   expected time and no worst-case call bound would need growable buffers, and then
   handlers are no longer memory-neutral per call.
4. **Adversary time under rewinding must be worst-case.** An expected-time bound proved
   against `advIdeal` says nothing about `A` against `replayImpl`, whose answers are
   correlated with the first run. Expected-time adversaries need the potential argument of
   `oracles.md` §9.
5. **Shared outer state with `link`.** `Implements.sum_pass` needs the handler to leave
   `I`'s state alone in law. That holds for the stateless tape and fails for the cursor
   tape. Use `subst` with a joint abstract world when the state is genuinely shared.
6. **`Avoids` is conservative.** Dead code that names a private register is rejected. The
   check is decidable, so the failure is clear: renumber, or relocate with `mapRegs`
   (deferred).

**Deferred, with a design:**
- the ABI handler `Handler.ofABI` and `Implements.ofABI` (§1.4);
- `Stmt.mapRegs`/`mapBufs` with `Exec.mapRegs`, for relocating adversary code and for nested
  linking with overlapping windows;
- an expected per-call cost;
- the meter and potential for growing handler state;
- an RO-consistency wrapper (an RO in buffers implementing
  `(lazyRO k).record q`, linked under the adversary's hash oracle);
- the forking-lemma probability bound on the abstract experiment (pure mathematics about
  `A`'s runs; mirror VCVio's `fork`);
- a log-and-forward handler into the extractor's own `lazyRO` (`α s (u, T) = (T, logView s)`),
  the first instance of `subst` with a stateful outer oracle.

**Not adopted from L2, and why:**
- **A fixed ABI as the primitive:** see §1.3.
- **A relational `Rel` with an ideal copy of `σ` and a `pass` field:** a functional `α`
  covers every planned handler, and shared state is handled by choosing `J`.
- **A weighted time law:** unnecessary with a sure `K`. The time slack is pathwise, inside
  `LinkRel`.
- **The `ℝ≥0∞` ghost meter and `ProbTripleE.link`:** deferred (risk 2).
- **`AdvSpec` through `UTriple`/`of_uniform`:** replaced by the Exec-level `Stmt.Bound`,
  which needs no new probability infrastructure.
- **`Exec.coherent_of_agreeLo`:** unnecessary, because the rewind restores `A`'s region
  exactly and both abstract runs start from the same state.
