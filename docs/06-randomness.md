# Random Word Tapes and Composition

[Documentation](00-overview.md)

Randomness is one oracle.
The tape is the one-port interface `tapeSpec` (`rand : 0 → 1`), and `Stmt.rand d` is the call `.query HasTape.tape [d] []`: one word from the tape port into register `d`, at time `1`, memory-neutral.
The machine state has no tape and no cursor.
What the tape *does* is an implementation of the port (see [Oracles](07-oracles.md)): a uniform sampler, or a fixed tape.
No instruction can inspect, seek or rewind it.
Elapsed cost is also unavailable to programs: `Exec.withCostModel` proves that changing prices preserves safe termination, the transcript, the final state, and both memory costs.

## Tapes as Implementations

[Uniform.lean](../Caliper/Uniform.lean) defines the uniform word law and the two samplers:

```lean
noncomputable def uniformPMF (w : ℕ) : PMF (Word w) :=
  PMF.ofFintype (fun _ => ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹) Word.sum_uniform

noncomputable def uniformImpl : Impl TapeOp Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

noncomputable def uniformCursor : Impl TapeOp ℕ w :=
  fun _ _ n => (uniformPMF w).map fun v => some ([v], n + 1)
```

`uniformImpl` is stateless: independence of successive draws is a property of the implementation, so no cursor is needed.
`uniformCursor` is the same law counting its calls; `ProbTriple.uniformCursor_iff` moves every cursor-blind specification between the two.
A transcript of `k` well-shaped draws weighs `(2^w)⁻¹ ^ k` under `uniformImpl` (`trace_uniform`).

A fixed tape is a deterministic implementation whose hidden state is the cursor ([Tape.lean](../Caliper/Tape.lean)):

```lean
abbrev RandomTape (w : ℕ) := ℕ → Word w

def tapeD (tape : RandomTape w) : DImpl TapeOp ℕ w := fun _ _ pos => some ([tape pos], pos + 1)
```

A replay moves the cursor by exactly the number of draws (`replay_tapeD_cursor`) and only depends on the words it read (`replay_tapeD_withTape`).
The reference interpreter `run S C H fuel c s st` runs against any deterministic implementation, so a fixed-tape run is `run tapeSpec C (tapeD tape) …`, returning the final cursor with the state.
Fuel is an interpreter limit, not an observable clock; `run_mono` and `run_complete` relate it to unbounded executions.
Query-free code is oracle-independent: its runs have the empty transcript, so they are runs against every interface and every implementation (`Exec.respec_of_queryFree`, `ProbTriple.of_triple`).

## Runtime and Result Probabilities

There is no measure on infinite tapes.
The one semantic functional `wp` is a countable sum over terminating transcripts of the implementation's weight ([WP.lean](../Caliper/WP.lean)); faults, divergence and oracle aborts contribute nothing, and nothing is conditioned on termination.
A result probability is the expectation of an indicator, for example `wp tapeSpec uniformImpl C c s () (fun r _ => ind (Q r.1))`.

The runtime law packages the time observable as a PMF on `ℕ∞`:

```lean
noncomputable def runTimePMF (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) : PMF ℕ∞ :=
  ⟨fun t => wp S I C c s σ₀ (fun o _ => ind ((o.2.1 : ℕ∞) = t)) +
      if t = ⊤ then 1 - wp S I C c s σ₀ (fun _ _ => 1) else 0, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_add, ← wp_tsum, tsum_ite_eq]
    simp_rw [tsum_ind_coe_eq]
    exact add_tsub_cancel_of_le wp_one_le_one⟩
```

The atom at `n` is the probability of terminating safely in time `n` (`runTimePMF_coe`); the atom at `⊤` is the mass that faults, diverges or aborts (`runTimePMF_top`).
Generic `PMF.expect`, `PMF.expect_map`, and `PMF.expect_bind` provide expectation and its composition laws.

## Sequential Composition

`ProbTriple S I C P c Q T D M` gives almost-sure safe termination with postcondition `Q` and memory bounds, plus expected time at most `T` ([ProbTriple.lean](../Caliper/ProbTriple.lean)):

```lean
def ProbTriple (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ T
```

The first conjunct puts mass one on good outcomes; the second bounds the expected time, read off the same functional (`ProbTriple.runTime_expect_le` restates it on `runTimePMF`).
Its sequence rule gives `T₁ + T₂`, `D₁ + D₂`, and `max M₁ (D₁ + M₂)`.
It rests on the exact sequencing law `wpT_seq`, an equality from the chain rule of transcript weights and prefix uniqueness of terminating transcripts.
No unread-tail independence argument is needed: the second program's draws are fresh because the sampler is, and the hidden state (for `uniformImpl`, none) is the only channel between the two halves.
A callee may start after a caller that consumed a random number of words, and its input registers may carry random values returned by the caller: its specification must hold for each state satisfying the intermediate postcondition.
Deterministic subroutines enter through `ProbTriple.of_triple`.

## Unbounded Retry

`retryZero r` draws until it sees zero.
The loop itself is one line in [Retry.lean](../Caliper/Retry.lean), generic in the port type:

```lean
def retryZero [HasTape ι] (r : Reg) : Stmt ι w := .whileNZ (Stmt.rand r) r .skip
```

Against `uniformImpl` its running time is exactly geometric: `n + 1` attempts with probability `(1 - 2^-w)^n · 2^-w` (`retryZero_timeProb`), each attempt one call and one branch.
Hence it terminates almost surely (`retryZero_almostSure`), and its expected time is exactly `2^w · (1 + C.branch)` (`retryZero_spec`, `retryZero_expect`).
The proof also covers `w = 0`.
On a fixed tape, `retryZero_tapeD` and its converse `retryZero_tapeD_inv` give the exact run when the first zero after the cursor is at offset `n`: `n + 1` draws, time `(n + 1) · (1 + C.branch)`, cursor `pos + n + 1`.
A tape without any zero never terminates (`retryZero_no_zero`, `run_retryZero_no_zero`).

With one-bit words each attempt succeeds with probability $1/2$.
We expect two attempts, each costing one call and one branch; hence the expected unit cost is four.
These runnable examples from [CaliperExamples/Retry.lean](../CaliperExamples/Retry.lean) check the expectation and replay a fixed tape with three failures followed by a success:

```lean
example :
    (runTimePMF tapeSpec uniformImpl .unit (retryZero 0) (State.init 1) ()).expect
      ENat.toENNReal = 4 := by
  rw [retryZero_timePMF_expect]
  norm_num [CostModel.unit]

example : (run tapeSpec .unit (tapeD fun i => if i < 3 then (1 : Word 1) else 0) 20
    (retryZero 0) (State.init 1) 0).map
    (fun (s, pos, _, t, d, p) => (s.regs 0, pos, t, d, p)) = some (0, 4, 8, 0, 0) := by
  decide
```

The replay returns result zero, leaves the cursor at four, takes eight time units, and allocates no buffers.
Its fixed cost and the expected cost answer different questions.
[CaliperExamples/Composition.lean](../CaliperExamples/Composition.lean) composes the retry with one more draw: expected costs add (`retry_then_sample`, expected time `5`), and the draw after a random-length retry is uniform with nothing conditioned on termination (`retry_then_sample_uniform`).

The top-level `CaliperExamples` Lake library is a default build target and an explicit CI target.
It checks fixed-tape replay and proves probability and resource statements.
The RV64 differential suite continues to cover the supported deterministic lowering; oracle calls report an explicit unsupported-backend error.

## What the Migration Removed

The measure-theoretic tape layer (the infinite-product measure `uniformTape`, its cylinder and prefix/tail independence lemmas, the measure-based `runTime`/`resultProb`) is gone; every result built on it was re-proved natively over transcript sums.
Two bridges of the old layer have no counterpart and were removed deliberately:

- `ProbTriple.of_forall_triple` (a fixed-tape triple for every tape gives a probabilistic triple). Fixed-tape reasoning now enters `ProbTriple` through `ProbTriple.of_tripleD` against a Dirac world, and uniform-world triples are proved natively with the draw rule `ProbTriple.rand`, the query rule and the loop rules.
- `ProbTriple.of_countable_cases` (countably many terminating cases whose masses sum to one). Its role is taken by the exact `wp` laws: `wpT_seq`, `wp_while`, and the truncation law `wp_whileNZ_eq_iSup`, as in `retryZero_timeProb`.

Inside Caliper there is no longer a cross-check between the transcript-sum semantics and an independent measure semantics: the transcript sum is the semantics.
The independent operational check is in the separate package [bridges/vcvio](../bridges/vcvio/README.md): `adequacy` and `adequacy_evalDist` prove that the clocked `wpT` is the supremum over fuel of the law of a free-monad denotation of the program run under VCVio's `simulateQ`.
Its laws (Kraft, exact sequencing, the query law) are proved once, and the interpreter certifies concrete runs (`wpT_of_run_cert`).
