import CaliperVCVio.EvalDist
import CaliperVCVio.Lift
import VCVio.CryptoFoundations.SeededFork

/-!
# Fork adequacy: Caliper's rewinding experiment and VCVio's seeded fork

Caliper's rewinding extractor `forkE` (`CaliperExamples/Rewind.lean`) is Caliper code over the tape
that runs arbitrary adversary code `A` twice: logged, then replayed. In the replay the fork
oracle's last logged answer (the fork point) and every later fork-oracle answer are fresh; every
other oracle, the coins included, replays its log by position while it lasts, then goes fresh.
Its law (`forkE_dist`, proved in
Caliper) is a **two-stage experiment**: `A` against a fresh oracle with an answer log
(`Impl.record`), then `A` again against a replaying oracle started from that log. VCVio's
forking lemma is about `seededFork main qb js i cf` of an adversary `main : OracleComp spec α`.

This module states the bridge precisely, for any interface whose oracles take no argument words
and answer one word (`OneWordOracles`; the adversary interface `advSpec 0` of the example is one):

* VCVio's seeds and per-index budgets are per input point, so a fork "at the last query of an
  oracle" is a fork at one VCVio index only when the oracle takes no argument words. This is the
  relay pattern of VCVio's own Fiat–Shamir fork (`Unit →ₒ Chal`); a Caliper adversary meets it
  by routing its forked oracle through a zero-argument oracle;
* `seededForkRaw` is `seededFork` without its filters (the first run picks a fork point; the
  fresh answer differs from the old one; the second run picks the same fork point), returning
  both runs. `wp_seededFork_le_seededForkRaw` (proved): for every nonnegative observable, the
  expectation on `seededFork`'s successes is at most the expectation on the raw fork. VCVio's
  lower bounds (`le_prEvent_isSome_seededFork_sq`) bound the raw fork from below once the
  classifier rejects failed runs (see `ForkAdequacy`);
* `ForkAdequacy` (**a named proposition, not proved**; see its docstring): the two-stage
  Caliper experiment equals the `𝒟`-expectation of the raw seeded fork of the adversary's
  clocked denotation, at the fork point "last query to the fork oracle". It is stated as a `Prop`
  so that no bridge theorem rests on it unproved.

Instantiated at the example's interface (`advSpec 0`, fork oracle `hash`), the left-hand side is
the right-hand side of `CaliperExamples.Rewind.forkE_dist` (with `replayAt .hash` for the
example's `replayImpl`), so `forkE_dist` and a proof of `ForkAdequacy` together would relate
the Caliper extractor to VCVio's seeded fork. The instantiation is not formalized here; it waits
on that proof.

The instances the fork lemmas need are provided for Caliper interfaces: `DecidableEq` of the
index (`instDecidableEqQ`), `Fintype`/`DecidableEq`/`Inhabited` ranges (`Spec.lean`),
`SampleableType`/`Finite`/`Nonempty` ranges and the uniform answer measure `uniformAnswers`
(here), and `unifSpec ⊂ₒ unifSpec + S.toSpec w` with its lawful version (`unifSpec_subSpec`,
`Tape.lean`). On the fork spec `unifSpec + S.toSpec w` the range instances are VCVio's own sum
instances, and the answer measure is VCVio's `UniformAnswerMeasure.add`.
-/

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι : Type} {w : ℕ}

/-! ## Instances for Caliper interfaces -/

instance instSampleableTypeRange (S : OSpec ι) (q : S.Q w) :
    SampleableType ((S.toSpec w).Range q) :=
  inferInstanceAs (SampleableType (List.Vector (Word w) (S.cod q.1)))

instance instFiniteRange (S : OSpec ι) (q : S.Q w) : Finite ((S.toSpec w).Range q) :=
  inferInstanceAs (Finite (List.Vector (Word w) (S.cod q.1)))

instance instNonemptyRange (S : OSpec ι) (q : S.Q w) : Nonempty ((S.toSpec w).Range q) :=
  ⟨default⟩

/-- Fresh uniform answers on a Caliper interface: the measure semantics of a Caliper
adversary's denotation against an ideal fresh-answer oracle (`advIdeal`). -/
@[reducible] noncomputable def uniformAnswers (S : OSpec ι) (w : ℕ) :
    UniformAnswerMeasure (S.toSpec w) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-! ## The two-stage Caliper experiment -/

/-- Every oracle takes no argument words and answers one word. -/
def OneWordOracles (S : OSpec ι) : Prop := ∀ o, S.dom o = 0 ∧ S.cod o = 1

/-- Fresh uniform one-word answers on every oracle (the example's `advIdeal`). -/
noncomputable def freshImpl : Impl ι Unit w := fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

/-- The replaying oracle's state: per oracle, the logged answers and a cursor. -/
structure ReplayLog (ι : Type) (w : ℕ) where
  log : ι → List (Word w)
  cur : ι → ℕ

/-- The replay state left by a first run's answer log, cursors at zero. -/
def ReplayLog.ofLog (L : ι → List (List (Word w))) : ReplayLog ι w :=
  ⟨fun o => (L o).map (·.headD 0), fun _ => 0⟩

/-- **The replaying oracle** forking at oracle `fp`: every oracle replays its log while it lasts,
except that `fp` stops one short (the last logged answer of `fp`, the fork point, and every
later `fp` answer are fresh); once an oracle goes fresh it stays fresh (the example's
`replayImpl` at `fp = hash`). -/
noncomputable def replayAt [DecidableEq ι] (fp : ι) : Impl ι (ReplayLog ι w) w := fun o _ st =>
  let lim := if o = fp then (st.log o).length - 1 else (st.log o).length
  if st.cur o < lim then
    PMF.pure (some ([(st.log o).getD (st.cur o) 0],
      ⟨st.log, Function.update st.cur o (st.cur o + 1)⟩))
  else (uniformPMF w).map fun v => some ([v], st)

/-! ## The fork spec and the adversary's denotation -/

/-- VCVio's spec of the fork: randomness and the adversary's interface. -/
abbrev forkSpec (S : OSpec ι) (w : ℕ) := unifSpec + S.toSpec w

/-! The fork spec's range instances (`SampleableType`, `DecidableEq`, `Fintype`, `Inhabited`)
are VCVio's own instances on a sum spec, built from the per-summand ones; the bridge declares
none of its own on `unifSpec + S.toSpec w`, so there is no instance diamond with VCVio's
lemmas. The answer measure is VCVio's `UniformAnswerMeasure.add` of `unifSpec`'s and
`uniformAnswers` (the term VCVio's instance search builds when `uniformAnswers` is a local
instance). -/

noncomputable instance instUniformForkSpec (S : OSpec ι) : UniformAnswerMeasure (forkSpec S w) :=
  letI := uniformAnswers S w
  UniformAnswerMeasure.add (spec := unifSpec) (S.toSpec w)

example (S : OSpec ι) : ∀ t, SampleableType ((forkSpec S w).Range t) := inferInstance
example (S : OSpec ι) : ∀ t, DecidableEq ((forkSpec S w).Range t) := inferInstance

/-- A zero-argument oracle as a VCVio index. -/
def oracleQ (S : OSpec ι) (hS : OneWordOracles S) (o : ι) : S.Q w := ⟨o, ⟨[], (hS o).1.symm⟩⟩

/-- **The adversary as a VCVio adversary**: its clocked denotation, lifted to the fork spec. -/
def advMain (S : OSpec ι) (C : CostModel) (n B : ℕ) (A : Stmt ι w) (s : State w) :
    OracleComp (forkSpec S w) (Option (Res ι w)) :=
  liftComp (denote S C n B A s).run (forkSpec S w)

/-- The fork point: the last query to the fork oracle `fp` of the first run. -/
def lastAt [DecidableEq ι] (fp : ι) : Option (Res ι w) → ℕ
  | some (τ, _) => queries fp τ - 1
  | none => 0

/-- **The seeded fork without its filters**: run against a random seed, then again against the
seed truncated at the fork point of the oracle `i` with a fresh answer there. -/
def seededForkRaw {ι' α : Type} [DecidableEq ι'] {spec : OracleSpec ι'}
    [∀ i, SampleableType (spec.Range i)] [unifSpec ⊂ₒ spec] (main : OracleComp spec α)
    (qb : ι' → ℕ) (js : List ι') (i : ι') (cf : α → ℕ) : OracleComp spec (α × α) := do
  let seed ← liftComp (generateSeed spec qb js) spec
  let x₁ ← (simulateQ seededOracle main).run' seed
  let u ← liftComp ($ᵗ spec.Range i) spec
  let x₂ ← (simulateQ seededOracle main).run' ((seed.takeAtIndex i (cf x₁)).addValue i u)
  return (x₁, x₂)

/-- **VCVio's filtered fork is below the raw fork.** For every answer measure and every
nonnegative observable `g` of the two runs, the expectation of `g` on `seededFork`'s successes
is at most its expectation on `seededForkRaw` with the same fork index (`none` read as `0`):
`seededFork` runs the same seed, first run, fresh answer and second run, and only discards
outcomes. A VCVio lower bound on the filtered fork's `isSome`
(`le_prEvent_isSome_seededFork_sq`) bounds `g` on the raw fork only where acceptance implies
`g = 1`, which for `forkObs` needs a classifier that rejects failed runs (see `ForkAdequacy`). -/
theorem wp_seededFork_le_seededForkRaw {ι' α : Type} [DecidableEq ι'] {spec : OracleSpec ι'}
    [∀ i, SampleableType (spec.Range i)] [∀ i, DecidableEq (spec.Range i)] [unifSpec ⊂ₒ spec]
    [OracleSpec.AnswerMeasure spec] (main : OracleComp spec α) (qb : ι' → ℕ) (js : List ι')
    (i : ι') (cf : α → Option (Fin (qb i + 1))) (g : α × α → ℝ≥0∞) :
    OracleComp.ProgramLogic.wp (seededFork main qb js i cf) (fun r => r.elim 0 g) ≤
      OracleComp.ProgramLogic.wp
        (seededForkRaw main qb js i (fun x => (cf x).elim 0 Fin.val)) g := by
  unfold seededFork seededForkRaw
  simp only [OracleComp.ProgramLogic.wp_bind]
  refine OracleComp.ProgramLogic.wp_mono _ fun seed => ?_
  refine OracleComp.ProgramLogic.wp_mono _ fun x₁ => ?_
  rcases hc : cf x₁ with _ | k
  · simp only [OracleComp.ProgramLogic.wp_pure]
    exact zero_le
  · simp only [Option.elim, OracleComp.ProgramLogic.wp_bind]
    refine OracleComp.ProgramLogic.wp_mono _ fun u => ?_
    split
    · simp only [OracleComp.ProgramLogic.wp_pure]
      exact zero_le
    · rw [OracleComp.ProgramLogic.wp_bind]
      refine OracleComp.ProgramLogic.wp_mono _ fun x₂ => ?_
      split <;> simp

/-- `wp_seededFork_le_seededForkRaw` in the `𝒟`-integral form of `ForkAdequacy`'s right side. -/
theorem lintegral_seededFork_le_seededForkRaw {ι' α : Type} [DecidableEq ι']
    {spec : OracleSpec ι'} [∀ i, SampleableType (spec.Range i)] [∀ i, DecidableEq (spec.Range i)]
    [unifSpec ⊂ₒ spec] [OracleSpec.AnswerMeasure spec]
    [MeasurableSpace (α × α)] [DiscreteMeasurableSpace (α × α)]
    [MeasurableSpace (Option (α × α))] [DiscreteMeasurableSpace (Option (α × α))]
    (main : OracleComp spec α) (qb : ι' → ℕ) (js : List ι') (i : ι')
    (cf : α → Option (Fin (qb i + 1))) (g : α × α → ℝ≥0∞) :
    ∫⁻ r, r.elim 0 g ∂𝒟[seededFork main qb js i cf] ≤
      ∫⁻ z, g z ∂𝒟[seededForkRaw main qb js i (fun x => (cf x).elim 0 Fin.val)] := by
  rw [← OracleComp.ProgramLogic.wp_eq_lintegral _ _ Measurable.of_discrete,
    ← OracleComp.ProgramLogic.wp_eq_lintegral _ _ Measurable.of_discrete]
  exact wp_seededFork_le_seededForkRaw main qb js i cf g

/-- The observable: both runs' outcomes. -/
def forkObs (f : Outcome w → Outcome w → ℝ≥0∞) : Option (Res ι w) × Option (Res ι w) → ℝ≥0∞
  | (some (_, r₁), some (_, r₂)) => f r₁ r₂
  | _ => 0

/-- The side conditions of `ForkAdequacy`: a priced branch, every terminating run of `A`
within time `TA`, and `js` listing every oracle once. -/
def ForkAdequacy.Hyps (S : OSpec ι) (C : CostModel) (A : Stmt ι w) (s : State w) (TA : ℕ)
    (js : List ι) : Prop :=
  1 ≤ C.branch ∧ (∀ τ s' t d p, Exec S C A s τ s' t d p → t ≤ TA) ∧ (∀ o, o ∈ js) ∧ js.Nodup

/-- **Fork adequacy, as a named proposition (not proved).** For adversary code `A` over an
interface whose oracles take no argument words and answer one word, under `ForkAdequacy.Hyps`
(every terminating run takes time at most `TA`, a priced branch, `js` lists every oracle once), the
two-stage Caliper experiment (run `A` against fresh answers with a
log of at most `TA` answers per oracle, then run `A` again from the same start against the replaying oracle forking
at `fp`) has exactly the `𝒟`-expectation of VCVio's unfiltered seeded fork of `A`'s clocked
denotation, with budget `TA` per index on all oracles `js`, forking index `fp` at the last `fp`
query of the first run.

The result space is discrete (`DiscreteMeasurableSpace`): on a coarser σ-algebra the lower
integral of `forkObs f` can collapse to `0` (with the indiscrete one, every measurable minorant
is constant and `forkObs f (none, none) = 0`), and the equality would fail even for `skip`.

It is a `Prop`, not a theorem, so that nothing importing the bridge can use it unproved: a
result that needs it takes `ForkAdequacy …` as a hypothesis, and the hypothesis shows in its
statement.

Plan for a proof:
1. Work on successful transcripts only. The time bound of `Hyps` bounds terminating runs, not unfinished ones: a
   program that queries forever has no terminating run, so it meets `hT` even at `TA = 0`, and
   the `TA`-bounded recorder aborts on it. Both sides give such paths weight zero (`f` is read
   only on two successes, `forkObs` is `0` otherwise), so the plan never needs the recorder's
   abort branch to have mass zero. On a terminating transcript, `Exec.length_le_time` and the
   time bound of `Hyps`
   keep every per-oracle count within `TA`, so `wpT_record` replaces the recorder by `freshImpl`
   and its log by the transcript's answers there.
2. `adequacy_fuel` (proved) turns each stage, restricted to runs with time `≤ TA`, into the law
   of the clocked denotation under `simulateQ`.
3. Seeded first run: `generateSeed` followed by `seededOracle` has the law of fresh uniform
   answers jointly with the consumed prefix of the seed (VCVio: the seed-averaged run has the
   law of `main`); on a successful run the consumed prefix is the answer log.
4. Seeded second run: the seed truncated at `lastAt fp` with a fresh `u` answers the first
   `len - 1` queries of `fp` from the log and the rest freshly (`replayAt`'s `fp` branch). The
   other oracles' seed beyond the consumed prefix is independent of the first run, hence equal in
   law to `replayAt`'s fresh answers after the log. Under adaptive oracle selection this
   conditional freshness is the substantive obligation.
5. Combine by Fubini over the seed (`tsum` reindexing through `evalDist_eq_toPMF`).

**Transferring VCVio's lower bound needs a success classifier.** `wp_seededFork_le_seededForkRaw`
compares the *same* observable on both sides. VCVio's `le_prEvent_isSome_seededFork_sq` bounds
`isSome` of the filtered fork, which counts an accepted pair even when an inner denotation
failed, whereas `forkObs` pays `0` there. To bound the Caliper experiment from below, choose the
classifier `cf` to return `none` on a failed denotation (and on any run outside the intended
fork), agreeing with `lastAt fp` on successful runs. Then an accepted pair has two successful
runs, so `isSome` is below `forkObs 1` on `seededFork`'s outcomes, and the chain
`seededFork → seededForkRaw → ForkAdequacy` goes through.

With `forkObs 1` that chain lower-bounds only the probability that both stages succeed. The
observable sees final outcomes, not transcripts, so a bound that carries forking information
(the fresh fork answer differs from the old one, both runs fork at the same index) needs an
observable `f` with: on the support of `seededFork`, acceptance implies `forkObs f = 1`. That
requires the adversary to record the fork-oracle answer it received in its final state (the relay
pattern), and a per-adversary lemma tying the recorded value to the seed.

**Scope.** Zero-argument, one-word oracles only: VCVio's seeds and budgets are per input point,
so a fork at "the last query of an oracle" is a fork at one VCVio index only for such oracles. The
example's `advSpec 0` qualifies. Its `toyA` (`CaliperExamples/Rewind.lean`) hashes a register,
so it runs at `advSpec 1` and is outside this statement. -/
def ForkAdequacy [DecidableEq ι] (S : OSpec ι) (hS : OneWordOracles S) (C : CostModel)
    (A : Stmt ι w) (s : State w) (TA : ℕ) (fp : ι) (js : List ι)
    (f : Outcome w → Outcome w → ℝ≥0∞)
    [MeasurableSpace (Option (Res ι w) × Option (Res ι w))]
    [DiscreteMeasurableSpace (Option (Res ι w) × Option (Res ι w))] : Prop :=
  ForkAdequacy.Hyps S C A s TA js → ∀ {n : ℕ}, A.depth + TA + 1 ≤ n →
    wp S (freshImpl.record (fun _ => TA)) C A s ((), fun _ => []) (fun r₁ L =>
        wp S (replayAt fp) C A s (ReplayLog.ofLog L.2) (fun r₂ _ => f r₁ r₂)) =
      ∫⁻ z, forkObs f z ∂𝒟[seededForkRaw (advMain S C n TA A s) (fun _ => TA)
        (js.map fun o => .inr (oracleQ S hS o)) (.inr (oracleQ S hS fp)) (lastAt fp)]


end CaliperVCVio
