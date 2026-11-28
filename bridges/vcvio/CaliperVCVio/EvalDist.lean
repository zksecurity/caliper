import CaliperVCVio.Adequacy

/-!
# Adequacy against VCVio handlers, in VCVio's measure semantics

VCVio's semantics is Measure-valued (`evalDist`, `𝒟[·]`, provided by PolyFun's
`EvalDistSemantics`), and VCVio's policy forbids PMF. Caliper is PMF/`tsum`-based. The single
crossing point is `evalDist_eq_toPMF`: on a discrete σ-algebra, VCVio's `𝒟[mx]` is the measure
of the bridge's PMF fold `toPMF mx`. It lives here, in the bridge, not in VCVio.

* `adequacy_evalDist`: for an oracle written once as a VCVio handler `h`, Caliper's clocked
  `wpT` against `ofHandler S h` is the supremum over fuel of the `𝒟`-expectation of the success
  observable of `runVCV S h (denote …)`, an ordinary `ProbComp`.
* `runOpt`: the same run as an `OptionT ProbComp` computation, merging the three kinds of
  failure (oracle abort, program fault/clock-out/fuel-out) into VCVio's `failure`
  (`lintegral_runOpt`). Reading the result with `getD default` is sound only if `default`
  loses the game (`lintegral_getD_eq`).
-/

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ : Type} {w : ℕ}

/-! ## PMFs on discrete σ-algebras -/

section discrete
variable {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]

theorem PMF.toMeasure_eq_sum_dirac (p : PMF α) :
    p.toMeasure = Measure.sum fun x => p x • Measure.dirac x := by
  ext s hs
  rw [Measure.sum_apply _ hs, PMF.toMeasure_apply_eq_tsum]
  congr 1; funext x
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hx : x ∈ s <;> simp [hx]

/-- On a discrete σ-algebra, integrating against a PMF's measure is a `tsum`. -/
theorem PMF.lintegral_toMeasure (p : PMF α) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂p.toMeasure = ∑' x, p x * g x := by
  rw [PMF.toMeasure_eq_sum_dirac, lintegral_sum_measure]
  congr 1; funext x
  rw [lintegral_smul_measure, lintegral_dirac' x Measurable.of_discrete, smul_eq_mul]

end discrete

/-- The uniform answer measure of `unifSpec` is `unifPMF`. -/
theorem lintegral_uniformOn_fin (n : ℕ) (g : Fin (n + 1) → ℝ≥0∞) :
    ∫⁻ x, g x ∂(ProbabilityTheory.uniformOn Set.univ : Measure (Fin (n + 1))) =
      ∑' x, unifPMF n x * g x := by
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, lintegral_smul_measure,
    Measure.restrict_univ, lintegral_count]
  simp only [Measure.count_univ, unifPMF_apply, smul_eq_mul]
  rw [ENNReal.tsum_mul_left]
  congr 2
  simp

/-- **VCVio's measure semantics of `ProbComp` is the measure of the PMF fold.** On any discrete
σ-algebra (conventionally `⊤`). Induction on the computation: `pure` is a Dirac mass, a query
is the uniform answer measure, `bind` is the Giry bind. -/
theorem evalDist_eq_toPMF {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp α) : 𝒟[mx] = (toPMF mx).toMeasure := by
  induction mx using OracleComp.inductionOn with
  | pure a => rw [evalDist_pure, toPMF_pure, PMF.toMeasure_pure]
  | query_bind n k ih =>
    ext s hs
    rw [evalDist_bind_of_discrete, Measure.bind_apply hs (Measurable.of_discrete).aemeasurable]
    simp only [ih]
    erw [evalDist_liftM_query_uniform]
    rw [toPMF_bind, toPMF_query, PMF.toMeasure_bind_apply _ _ _ hs]
    exact lintegral_uniformOn_fin n _

/-! ## Support -/

/-- **A positive-probability outcome of the PMF fold is in VCVio's (structural) support.** -/
theorem mem_support_of_toPMF_ne_zero {α : Type} (mx : ProbComp α) (a : α)
    (h : toPMF mx a ≠ 0) : a ∈ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure b =>
    rw [toPMF_pure, PMF.pure_apply] at h
    have : a = b := by by_contra hab; exact h (ite_eq_right hab)
    subst this
    simp
  | query_bind n k ih =>
    rw [toPMF_bind, toPMF_query, PMF.bind_apply] at h
    obtain ⟨u, hu⟩ : ∃ u, unifPMF n u * toPMF (k u) a ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (tsum_eq_zero_iff.mpr hc)
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query _ _, ih u (right_ne_zero_of_mul hu)⟩

/-- **Support of `ofHandler` vs VCVio support.** A positive-probability answer of the Caliper
implementation of a VCVio handler is in the VCVio support of the handler's run: Caliper
`ProbTriple` side conditions on answers (`query_of_lossless`'s `hQ`) are discharged by VCVio
support reasoning. -/
theorem ofHandler_support {S : OSpec ι}
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (q : S.Q w) (st : σ)
    (a : Vec w (S.cod q.1)) (st' : σ)
    (hne : ofHandler S h q.1 q.2.toList st (some (a.toList, st')) ≠ 0) :
    some (a, st') ∈ support ((h q).run st).run := by
  rw [ofHandler_apply_some] at hne
  exact mem_support_of_toPMF_ne_zero _ _ hne

/-! ## Adequacy, VCVio form -/

section adequacy
variable {S : OSpec ι} {C : CostModel}

/-- **Adequacy, VCVio form.** For an oracle written once as a VCVio handler `h` (stateful,
randomized, aborting), Caliper's `wpT` against `ofHandler S h`, restricted to runs within the
clock, is the supremum over fuel of the `𝒟`-expectation of the success observable of the
denotation simulated by the very same handler. -/
theorem adequacy_evalDist [MeasurableSpace (Option (Option (Res ι w) × σ))]
    [DiscreteMeasurableSpace (Option (Option (Res ι w) × σ))]
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (B : ℕ) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S (ofHandler S h) C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') =
      ⨆ n, ∫⁻ x, obs f x ∂𝒟[runVCV S h (denote S C n B c s) σ₀] := by
  rw [adequacy]
  congr 1; funext n
  rw [evalDist_eq_toPMF, PMF.lintegral_toMeasure, toPMF_runVCV]
  rfl

/-- **Adequacy, VCVio form, at finite fuel**: with a priced branch, fuel `depth c + B + 1`. -/
theorem adequacy_evalDist_fuel [MeasurableSpace (Option (Option (Res ι w) × σ))]
    [DiscreteMeasurableSpace (Option (Option (Res ι w) × σ))] (hbr : 1 ≤ C.branch)
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (B : ℕ) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) {n : ℕ}
    (hn : c.depth + B + 1 ≤ n) :
    ∫⁻ x, obs f x ∂𝒟[runVCV S h (denote S C n B c s) σ₀] =
      wpT S (ofHandler S h) C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') := by
  obtain ⟨n₀, hn₀⟩ := adequacy_fuel (S := S) (C := C) hbr B c s
  rw [evalDist_eq_toPMF, PMF.lintegral_toMeasure, toPMF_runVCV]
  have key := fun m (hm : c.depth + B + 1 ≤ m) => (denoteWeight_fuel (S := S) (C := C) hbr B c s
    f · hm)
  rw [← denoteLaw.eq_1, denoteLaw_eq_tsum, wpT_clock_eq_tsum]
  congr 1; funext τ; congr 1; funext σ'
  rw [key n hn τ σ']

/-- **Advantage transfer needs worst-case time, and gets it uniformly in the oracle.** A
reduction re-simulates the adversary's oracles, so the adversary's time bound must hold against
*every* handler the reduction plugs in. A worst-case bound on `Exec` (a fact about the program
alone) does: for every VCVio handler `h`, the clock-`B` denotation at fuel `depth c + B + 1`
has exactly Caliper's (unclocked) `wpT` against `ofHandler S h` as its `𝒟`-law. An
expected-time `ProbTriple` is per implementation; to transfer it, prove it for every handler
meeting the reduction's contract and apply `ProbTriple.prEvent_success` to each. -/
theorem adequacy_evalDist_of_time_le [MeasurableSpace (Option (Option (Res ι w) × σ))]
    [DiscreteMeasurableSpace (Option (Option (Res ι w) × σ))] (hbr : 1 ≤ C.branch) {B : ℕ}
    {c : Stmt ι w} {s : State w} (hT : ∀ τ s' t d p, Exec S C c s τ s' t d p → t ≤ B)
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) {n : ℕ} (hn : c.depth + B + 1 ≤ n) :
    ∫⁻ x, obs f x ∂𝒟[runVCV S h (denote S C n B c s) σ₀] =
      wpT S (ofHandler S h) C c s σ₀ f := by
  rw [evalDist_eq_toPMF, PMF.lintegral_toMeasure, toPMF_runVCV]
  exact denoteLaw_eq_wpT_of_time_le hbr (ofHandler S h) hT σ₀ f hn

end adequacy

/-! ## Events, in VCVio's `Pr{…}[…]` notation -/

/-- **VCVio's event probability of a `ProbComp`** is the `tsum` of the indicator against the
PMF fold. -/
theorem prEvent_eq_tsum {α : Type} (mx : ProbComp α) (p : α → Prop) :
    Pr{let x ← mx}[p x] = ∑' x, toPMF mx x * ind (p x) := by
  classical
  rw [prEvent_def, evalDist_eq_toPMF, PMF.toMeasure_apply_singleton _ _
    (MeasurableSet.singleton _), toPMF_map, PMF.map_apply]
  congr 1; funext x
  by_cases hx : p x
  · simp [hx]
  · simp [hx]

/-- The success event of a run: the program terminated within the clock, no oracle aborted,
and the result satisfies `P`. -/
def Succeeds (P : Transcript ι w → Outcome w → σ → Prop) : Option (Option (Res ι w) × σ) → Prop
  | some (some (τ, r), σ') => P τ r σ'
  | _ => False

theorem ind_succeeds (P : Transcript ι w → Outcome w → σ → Prop)
    (x : Option (Option (Res ι w) × σ)) :
    ind (Succeeds P x) = obs (fun τ r σ' => ind (P τ r σ')) x := by
  rcases x with _ | ⟨_ | ⟨τ, r⟩, σ'⟩
  · exact ind_false id
  · exact ind_false id
  · rfl

section events
variable {S : OSpec ι} {C : CostModel}

/-- **Adequacy as a VCVio event.** The probability, in VCVio's `Pr{…}[…]` notation, that the
clock-`B` run of `c` under the VCVio handler `h` succeeds with `P` is Caliper's clocked `wpT` of
`P` against `ofHandler S h` (fuel `depth c + B + 1`, priced branch). -/
theorem prEvent_success (hbr : 1 ≤ C.branch)
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (B : ℕ) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (P : Transcript ι w → Outcome w → σ → Prop) {n : ℕ}
    (hn : c.depth + B + 1 ≤ n) :
    Pr{let x ← runVCV S h (denote S C n B c s) σ₀}[Succeeds P x] =
      wpT S (ofHandler S h) C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * ind (P τ r σ')) := by
  rw [prEvent_eq_tsum, toPMF_runVCV, ← denoteLaw_eq_clock hbr _ B c s σ₀ _ hn]
  unfold denoteLaw
  congr 1; funext x
  rw [ind_succeeds]

/-- **A Caliper expected-time bound as a VCVio probability.** Under a `ProbTriple` with expected
time `T` against `ofHandler S h`, the clock-`B` run of the same program under the same VCVio
handler succeeds with the postcondition with VCVio probability at least `1 - T/(B+1)`. -/
theorem _root_.Caliper.ProbTriple.prEvent_success (hbr : 1 ≤ C.branch)
    {h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))} {P Q : State w → σ → Prop}
    {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} (hpt : ProbTriple S (ofHandler S h) C P c Q T D M)
    {s : State w} {σ₀ : σ} (hP : P s σ₀) (B : ℕ) {n : ℕ} (hn : c.depth + B + 1 ≤ n) :
    1 - ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * T ≤
      Pr{let x ← runVCV S h (denote S C n B c s) σ₀}[Succeeds (fun _ r σ' => Q r.1 σ') x] := by
  rw [prEvent_eq_tsum, toPMF_runVCV]
  refine (hpt.denote_success_fuel hbr hP B hn).trans (le_of_eq ?_)
  unfold denoteLaw
  congr 1; funext x
  rw [ind_succeeds]

end events

/-! ## Failure on the VCVio side: `OptionT` -/

/-- Merge the two failure layers of a run into one `Option`: oracle aborts and program
faults, clock-outs and fuel-outs all become `none`. -/
def flatten {α : Type} : Option (Option α × σ) → Option (α × σ)
  | some (some a, σ') => some (a, σ')
  | _ => none

/-- **The run as VCVio's failure monad**: an `OptionT ProbComp` computation whose `failure` is
every kind of missing mass of the Caliper run. -/
def runOpt (S : OSpec ι) (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) {α : Type}
    (mx : Den S w α) (σ₀ : σ) : OptionT ProbComp (α × σ) :=
  OptionT.mk (flatten <$> runVCV S h mx σ₀)

/-- The success observable of `runOpt` is the success observable of `runVCV`. -/
theorem lintegral_runOpt [MeasurableSpace (Option (Option (Res ι w) × σ))]
    [DiscreteMeasurableSpace (Option (Option (Res ι w) × σ))]
    [MeasurableSpace (Option (Res ι w × σ))] [DiscreteMeasurableSpace (Option (Res ι w × σ))]
    {S : OSpec ι} (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp)))
    (mx : Den S w (Res ι w)) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    ∫⁻ y, (y.elim 0 fun p => f p.1.1 p.1.2 p.2) ∂𝒟[(runOpt S h mx σ₀).run] =
      ∫⁻ x, obs f x ∂𝒟[runVCV S h mx σ₀] := by
  rw [evalDist_eq_toPMF, evalDist_eq_toPMF, PMF.lintegral_toMeasure, PMF.lintegral_toMeasure]
  simp only [runOpt, OptionT.run_mk, toPMF_map]
  rw [tsum_map_mul]
  congr 1; funext x
  rcases x with _ | ⟨_ | ⟨τ, r⟩, σ'⟩ <;> rfl

/-- **The same in VCVio's `OptionT` semantics.** `𝒟` of the `OptionT ProbComp` computation
`runOpt` (PolyFun's successful-output semantics: failure is discarded mass) integrates the
observable exactly as the success observable of `runVCV`. -/
theorem lintegral_evalDist_runOpt [MeasurableSpace (Option (Option (Res ι w) × σ))]
    [DiscreteMeasurableSpace (Option (Option (Res ι w) × σ))]
    [MeasurableSpace (Res ι w × σ)] [DiscreteMeasurableSpace (Res ι w × σ)]
    {S : OSpec ι} (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp)))
    (mx : Den S w (Res ι w)) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    ∫⁻ y, f y.1.1 y.1.2 y.2 ∂𝒟[runOpt S h mx σ₀] = ∫⁻ x, obs f x ∂𝒟[runVCV S h mx σ₀] := by
  rw [OptionT.evalDist_eq_dropNone, Measure.lintegral_dropNone _ Measurable.of_discrete]
  exact lintegral_runOpt h mx σ₀ f

/-- **`getD default` is sound only if `default` loses.** Reading a failing run's output as a
default value adds the failure mass to the default's event; if the default never wins
(`¬ E default`), the probability of winning is exactly the probability of a successful run
that wins. -/
theorem lintegral_getD_eq {α : Type} [MeasurableSpace (Option α)]
    [DiscreteMeasurableSpace (Option α)] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (mx : ProbComp (Option α)) (default : α) (E : α → Prop) (hE : ¬ E default) :
    ∫⁻ a, ind (E a) ∂𝒟[(fun o => o.getD default) <$> mx] =
      ∫⁻ o, (o.elim 0 fun a => ind (E a)) ∂𝒟[mx] := by
  rw [evalDist_eq_toPMF, evalDist_eq_toPMF, PMF.lintegral_toMeasure, PMF.lintegral_toMeasure,
    toPMF_map, tsum_map_mul]
  congr 1; funext o
  rcases o with _ | a
  · simp [ind_false hE]
  · rfl

end CaliperVCVio
