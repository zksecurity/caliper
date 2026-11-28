import CaliperVCVio.Walk

/-!
# Adequacy: Caliper's `wpT` is the law of the denotation under `simulateQ`

* `law_eq_tsum_trace`: for **any** free-monad tree over `S.toSpec w`, its law under
  `simulateQ (I.toQueryImpl S)` is a countable sum of Caliper transcript weights `trace`, over
  the transcripts that walk the tree to a leaf. This is a general fact about VCVio's
  `simulateQ` and Caliper's `trace`, proved by induction on the tree.
* `adequacy`: Caliper's transcript functional, restricted to runs within the clock, equals the
  supremum over fuel of the law of the denotation, for **every** implementation (arbitrary
  PMF, stateful, aborting). `adequacy_fuel`: with a priced branch, fuel `depth c + B + 1`
  already reaches it. `denoteLaw_mono`: the law is monotone in the fuel.
* Markov truncation (`wp_clockout_le`, `ProbTriple.clock_mass`, `ProbTriple.denote_success`):
  under an expected-time `ProbTriple`, the clock-`B` denotation succeeds with probability at
  least `1 - T/(B+1)`.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ : Type} {w : ℕ}

/-- The weight of a walk: a leaf reached with the whole transcript consumed. -/
def wv {β : Type} (o : Option (β × Transcript ι w)) (g : β → ℝ≥0∞) : ℝ≥0∞ :=
  match o with
  | some (b, []) => g b
  | _ => 0

/-- Pushing a PMF forward and integrating is integrating the composite. -/
theorem tsum_map_mul {α β : Type} (μ : PMF α) (f : α → β) (h : β → ℝ≥0∞) :
    ∑' b, μ.map f b * h b = ∑' a, μ a * h (f a) := by
  classical
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  congr 1; funext a
  simp only [ite_mul, zero_mul]
  rw [tsum_ite_eq]

/-- Integrating a bind of PMFs. -/
theorem tsum_bind_mul {α β : Type} (μ : PMF α) (F : α → PMF β) (h : β → ℝ≥0∞) :
    ∑' b, μ.bind F b * h b = ∑' a, μ a * ∑' b, F a b * h b := by
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  congr 1; funext a; congr 1; funext b
  ring

theorem tsum3_aux {X Y Z : Type} (A : X → ℝ≥0∞) (T : X → Y → Z → ℝ≥0∞) (W : Y → Z → ℝ≥0∞) :
    ∑' x, A x * ∑' y, ∑' z, T x y z * W y z = ∑' y, ∑' z, (∑' x, A x * T x y z) * W y z := by
  calc ∑' x, A x * ∑' y, ∑' z, T x y z * W y z
      = ∑' x, ∑' y, ∑' z, A x * (T x y z * W y z) := by
        congr 1; funext x; rw [← ENNReal.tsum_mul_left]; congr 1; funext y
        rw [← ENNReal.tsum_mul_left]
    _ = ∑' y, ∑' x, ∑' z, A x * (T x y z * W y z) := tsum_comm
    _ = ∑' y, ∑' z, ∑' x, A x * (T x y z * W y z) := by congr 1; funext y; exact tsum_comm
    _ = _ := by
        congr 1; funext y; congr 1; funext z
        rw [← ENNReal.tsum_mul_right]; congr 1; funext x; ring

section law
variable {S : OSpec ι}

/-- **The law of a tree is a transcript sum.** For any tree `t` over `S.toSpec w` and any
Caliper implementation `I`, integrating `g` against the law of `simulateQ (I.toQueryImpl S) t`
from `σ₀` is summing, over transcripts `τ` and final hidden states `σ'`, the Caliper weight
`trace I σ₀ τ σ'` times `g` at the leaf that `τ` walks the tree to. Aborts and ill-shaped
answers are missing mass on both sides. -/
theorem law_eq_tsum_trace (I : Impl ι σ w) {β : Type} (t : OracleComp (S.toSpec w) β)
    (g : β → σ → ℝ≥0∞) (σ₀ : σ) :
    ∑' x, (((simulateQ (I.toQueryImpl S) t).run σ₀).run : PMF (Option (β × σ))) x *
        (x.elim 0 fun p => g p.1 p.2) =
      ∑' τ, ∑' σ', trace I σ₀ τ σ' * wv (walk S t τ) (fun b => g b σ') := by
  classical
  induction t using OracleComp.inductionOn generalizing σ₀ with
  | pure b =>
    change ∑' x, (PMF.pure (some (b, σ₀))) x * _ = _
    rw [tsum_eq_single (some (b, σ₀)) (fun x hx => by simp [PMF.pure_apply, hx])]
    rw [tsum_eq_single [] ?_]
    · simp only [PMF.pure_apply, ↓reduceIte, Option.elim, one_mul, trace_nil, walk_pure, wv,
        ite_mul, zero_mul]
      rw [tsum_ite_eq]
    · intro τ hτ
      refine tsum_eq_zero_iff.mpr fun σ' => ?_
      rcases τ with _ | ⟨r, ρ⟩
      · exact absurd rfl hτ
      · simp [wv]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    change ∑' x, (((I.toQueryImpl S q >>= fun a => simulateQ (I.toQueryImpl S) (k a)).run σ₀).run :
      PMF (Option (β × σ))) x * _ = _
    rw [StateT.run_bind, OptionT.run_bind, Option.elimM]
    change ∑' x, (PMF.bind ((I q.1 q.2.toList σ₀).map (shapeAns (S.cod q.1))) fun o =>
      Option.elim o (PMF.pure none) fun p =>
        (((simulateQ (I.toQueryImpl S) (k p.1)).run p.2).run : PMF (Option (β × σ)))) x *
          (x.elim 0 fun p => g p.1 p.2) = _
    rw [tsum_bind_mul, tsum_map_mul]
    -- the left-hand side, over proper answers
    let H : List (Word w) → σ → ℝ≥0∞ := fun l σ₁ => (I q.1 q.2.toList σ₀) (some (l, σ₁)) *
      if hl : l.length = S.cod q.1 then
        ∑' τ, ∑' σ', trace I σ₁ τ σ' *
          wv (walk S (k (⟨l, hl⟩ : Vec w (S.cod q.1))) τ) (fun b => g b σ')
      else 0
    have hL : ∀ z : Option (List (Word w) × σ),
        (I q.1 q.2.toList σ₀) z * ∑' x, (Option.elim (shapeAns (S.cod q.1) z) (PMF.pure none)
          fun p => (((simulateQ (I.toQueryImpl S) (k p.1)).run p.2).run :
            PMF (Option (β × σ)))) x * (x.elim 0 fun p => g p.1 p.2) =
        z.elim 0 fun p => H p.1 p.2 := by
      intro z
      rcases z with _ | ⟨l, σ₁⟩
      · simp only [shapeAns, Option.elim]
        rw [tsum_eq_single none (fun x hx => by simp [PMF.pure_apply, hx])]
        simp
      · by_cases hl : l.length = S.cod q.1
        · simp only [shapeAns, H, hl, ↓reduceDIte, Option.elim]
          congr 1
          exact ih _ σ₁
        · simp only [shapeAns, H, hl, ↓reduceDIte, Option.elim, mul_zero]
          rw [tsum_eq_single none (fun x hx => by simp [PMF.pure_apply, hx])]
          simp
    have hLHS : (∑' z, (I q.1 q.2.toList σ₀) z * ∑' x, (Option.elim (shapeAns (S.cod q.1) z)
        (PMF.pure none) fun p => (((simulateQ (I.toQueryImpl S) (k p.1)).run p.2).run :
          PMF (Option (β × σ)))) x * (x.elim 0 fun p => g p.1 p.2)) = ∑' l, ∑' σ₁, H l σ₁ := by
      simp_rw [hL]
      rw [← (Option.some_injective (List (Word w) × σ)).tsum_eq (fun z hz => by
        rcases z with _ | z
        · exact absurd rfl hz
        · exact ⟨z, rfl⟩)]
      exact tsum_prod (f := H)
    -- the right-hand side, reindexed by the answer of the first call
    let e : List (Word w) × Transcript ι w → Transcript ι w :=
      fun p => ⟨q.1, q.2.toList, p.1⟩ :: p.2
    have he : Function.Injective e := by
      rintro ⟨l, ρ⟩ ⟨l', ρ'⟩ h
      simp only [e, List.cons.injEq, Query.mk.injEq, true_and] at h
      rw [h.1, h.2]
    let G : Transcript ι w → ℝ≥0∞ := fun τ => ∑' σ', trace I σ₀ τ σ' *
      wv (walk S (liftM ((S.toSpec w).query q) >>= k) τ) (fun b => g b σ')
    have hRHS : (∑' τ, G τ) = ∑' l, ∑' ρ, G (e (l, ρ)) := by
      rw [← he.tsum_eq (fun τ hτ => by
        rcases τ with _ | ⟨r, ρ⟩
        · exfalso; apply hτ
          refine tsum_eq_zero_iff.mpr fun σ' => ?_
          rw [walk_query_bind]; simp [wv]
        · by_cases hr : r.o = q.1 ∧ r.arg = q.2.toList
          · refine ⟨(r.ans, ρ), ?_⟩
            obtain ⟨o', x', a'⟩ := r
            simp only at hr
            obtain ⟨rfl, rfl⟩ := hr
            rfl
          · exfalso; apply hτ
            refine tsum_eq_zero_iff.mpr fun σ' => ?_
            rw [walk_query_bind]
            simp only
            rw [dite_eq_right_of_eq_false (eq_false fun h => hr ⟨h.1, h.2.1⟩)]
            simp [wv])]
      exact tsum_prod (f := fun l ρ => G (e (l, ρ)))
    rw [hLHS]
    change _ = ∑' τ, G τ
    rw [hRHS]
    congr 1; funext l
    have hwalk : ∀ ρ, walk S (liftM ((S.toSpec w).query q) >>= k) (e (l, ρ)) =
        if hl : l.length = S.cod q.1 then walk S (k (⟨l, hl⟩ : Vec w (S.cod q.1))) ρ
        else none := by
      intro ρ
      rw [walk_query_bind]
      by_cases hl : l.length = S.cod q.1
      · simp [e, hl]
      · simp [e, hl]
    simp only [G, hwalk, H]
    by_cases hl : l.length = S.cod q.1
    · simp only [hl, ↓reduceDIte, e, trace_cons]
      exact tsum3_aux _ _ _
    · simp [hl, wv]

end law

/-! ## Adequacy -/

section adequacy
variable {S : OSpec ι} {C : CostModel}

/-- The success weight of a walk of the denotation. -/
noncomputable def denoteWeight (S : OSpec ι) (C : CostModel) (n B : ℕ) (c : Stmt ι w)
    (s : State w) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) (τ : Transcript ι w)
    (σ' : σ) : ℝ≥0∞ :=
  wv (walkO S (denote S C n B c s) τ) (fun o => o.elim 0 fun x => f x.1 x.2 σ')

theorem obs_eq_elim (f : Transcript ι w → Outcome w → σ → ℝ≥0∞)
    (x : Option (Option (Res ι w) × σ)) :
    obs f x = x.elim 0 fun p => p.1.elim 0 fun y => f y.1 y.2 p.2 := by
  rcases x with _ | ⟨_ | ⟨τ, r⟩, σ'⟩ <;> rfl

/-- **The law of the denotation as a transcript sum.** -/
theorem denoteLaw_eq_tsum (I : Impl ι σ w) (n B : ℕ) (c : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    denoteLaw S C I n B c s σ₀ f =
      ∑' τ, ∑' σ', trace I σ₀ τ σ' * denoteWeight S C n B c s f τ σ' := by
  have h := law_eq_tsum_trace (S := S) I (denote S C n B c s).run
    (fun o σ' => o.elim 0 fun y => f y.1 y.2 σ') σ₀
  unfold denoteLaw runPMF
  simp_rw [obs_eq_elim]
  exact h

/-- The target weight: `wpT`'s integrand restricted to runs within the clock. -/
noncomputable def clockWeight (S : OSpec ι) (C : CostModel) (B : ℕ) (c : Stmt ι w)
    (s : State w) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) (τ : Transcript ι w)
    (σ' : σ) : ℝ≥0∞ :=
  ev (res S C c s τ) (fun r => ind (r.2.1 ≤ B) * f τ r σ')

/-- A nonzero walk weight is the clock weight (soundness of the walk). -/
theorem denoteWeight_le (n B : ℕ) (c : Stmt ι w) (s : State w)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) (τ : Transcript ι w) (σ' : σ) :
    denoteWeight S C n B c s f τ σ' ≤ clockWeight S C B c s f τ σ' := by
  unfold denoteWeight
  rcases hW : walkO S (denote S C n B c s) τ with _ | ⟨_ | ⟨τ', s', t, d, p⟩, ρ⟩
  · simp [wv]
  · rcases ρ with _ | _ <;> simp [wv]
  · rcases ρ with _ | ⟨r, ρ⟩
    · obtain ⟨rfl, he, ht⟩ := walk_denote_sound hW
      simp only [List.append_nil] at he ⊢
      simp only [wv, Option.elim, clockWeight, res_of_exec he, ev_some, ind_true ht, one_mul,
        le_refl]
    · simp [wv]

/-- With enough fuel the walk weight is the clock weight (completeness of the walk). -/
theorem denoteWeight_eventually (B : ℕ) (c : Stmt ι w) (s : State w)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) (τ : Transcript ι w) :
    ∃ n₀, ∀ n ≥ n₀, ∀ σ' : σ,
      denoteWeight S C n B c s f τ σ' = clockWeight S C B c s f τ σ' := by
  rcases hr : res S C c s τ with _ | ⟨s', t, d, p⟩
  · exact ⟨0, fun n _ σ' => le_antisymm (denoteWeight_le n B c s f τ σ')
      (by simp [clockWeight, hr])⟩
  · have he := res_eq_some_iff.mp hr
    by_cases ht : t ≤ B
    · obtain ⟨n₀, hn₀⟩ := walk_denote_complete (S := S) he ht []
      refine ⟨n₀, fun n hn σ' => ?_⟩
      simp only [List.append_nil] at hn₀
      simp only [denoteWeight, hn₀ n hn, wv, Option.elim, clockWeight, hr, ev_some,
        ind_true ht, one_mul]
    · exact ⟨0, fun n _ σ' => le_antisymm (denoteWeight_le n B c s f τ σ')
        (by simp [clockWeight, hr, ind_false ht])⟩

/-- With a priced branch, fuel `depth c + B + 1` already gives the clock weight. -/
theorem denoteWeight_fuel (hbr : 1 ≤ C.branch) (B : ℕ) (c : Stmt ι w) (s : State w)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) (τ : Transcript ι w) {n : ℕ}
    (hn : c.depth + B + 1 ≤ n) (σ' : σ) :
    denoteWeight S C n B c s f τ σ' = clockWeight S C B c s f τ σ' := by
  rcases hr : res S C c s τ with _ | ⟨s', t, d, p⟩
  · exact le_antisymm (denoteWeight_le n B c s f τ σ') (by simp [clockWeight, hr])
  · have he := res_eq_some_iff.mp hr
    by_cases ht : t ≤ B
    · have hW := walk_denote_complete_fuel (S := S) hbr he ht [] hn
      simp only [List.append_nil] at hW
      simp only [denoteWeight, hW, wv, Option.elim, clockWeight, hr, ev_some,
        ind_true ht, one_mul]
    · exact le_antisymm (denoteWeight_le n B c s f τ σ')
        (by simp [clockWeight, hr, ind_false ht])

theorem wpT_clock_eq_tsum (I : Impl ι σ w) (B : ℕ) (c : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') =
      ∑' τ, ∑' σ', trace I σ₀ τ σ' * clockWeight S C B c s f τ σ' := rfl

/-- **More fuel never loses a success**: the law of the denotation is monotone in the fuel. -/
theorem denoteLaw_mono (I : Impl ι σ w) (B : ℕ) (c : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    Monotone fun n => denoteLaw S C I n B c s σ₀ f := by
  intro n m hnm
  simp only [denoteLaw_eq_tsum]
  refine tsum_le_tsum fun τ => tsum_le_tsum fun σ' => ?_
  gcongr
  unfold denoteWeight
  rcases hW : walkO S (denote S C n B c s) τ with _ | ⟨_ | ⟨τ', s', t, d, p⟩, ρ⟩
  · simp [wv]
  · rcases ρ with _ | _ <;> simp [wv]
  · rw [walk_denote_mono hnm hW]

/-- Each fuel's law is below the clocked `wpT`. -/
theorem denoteLaw_le (I : Impl ι σ w) (n B : ℕ) (c : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    denoteLaw S C I n B c s σ₀ f ≤ wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') := by
  rw [denoteLaw_eq_tsum, wpT_clock_eq_tsum]
  refine tsum_le_tsum fun τ => tsum_le_tsum fun σ' => ?_
  gcongr
  exact denoteWeight_le n B c s f τ σ'

/-- **Adequacy.** Caliper's transcript functional, restricted to runs within the clock, is the
supremum over fuel of the law of the denotation simulated against the same implementation,
for every implementation. Faults, divergence and aborts are missing mass on both sides. -/
theorem adequacy (I : Impl ι σ w) (B : ℕ) (c : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') =
      ⨆ n, denoteLaw S C I n B c s σ₀ f := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => denoteLaw_le I n B c s σ₀ f)
  rw [wpT_clock_eq_tsum, ← tsum_prod, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  -- a finite set of (transcript, state) pairs is reached at a common fuel
  choose N hN using fun τ : Transcript ι w =>
    denoteWeight_eventually (S := S) (C := C) (σ := σ) B c s f τ
  let n := F.sup fun x => N x.1
  refine le_iSup_of_le n ?_
  rw [denoteLaw_eq_tsum, ← tsum_prod]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x hx => ?_)) (sum_le_tsum F)
  rw [hN x.1 n (Finset.le_sup (f := fun x => N x.1) hx) x.2]

/-- **The law at fuel `depth c + B + 1`** is the clocked `wpT` (with a priced branch). -/
theorem denoteLaw_eq_clock (hbr : 1 ≤ C.branch) (I : Impl ι σ w) (B : ℕ) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) {n : ℕ}
    (hn : c.depth + B + 1 ≤ n) :
    denoteLaw S C I n B c s σ₀ f = wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') := by
  rw [denoteLaw_eq_tsum, wpT_clock_eq_tsum]
  congr 1; funext τ; congr 1; funext σ'
  rw [denoteWeight_fuel hbr B c s f τ hn σ']

/-- **Adequacy at finite fuel.** With a priced branch (`1 ≤ C.branch`, part of
`CostModel.Admissible`), fuel `depth c + B + 1` already reaches the limit, uniformly in the
implementation, the initial hidden state and the observable. -/
theorem adequacy_fuel (hbr : 1 ≤ C.branch) (B : ℕ) (c : Stmt ι w) (s : State w) :
    ∃ n₀, ∀ n ≥ n₀, ∀ {σ : Type} (I : Impl ι σ w) (σ₀ : σ)
      (f : Transcript ι w → Outcome w → σ → ℝ≥0∞),
      denoteLaw S C I n B c s σ₀ f =
        wpT S I C c s σ₀ (fun τ r σ' => ind (r.2.1 ≤ B) * f τ r σ') := by
  refine ⟨c.depth + B + 1, fun n hn σ I σ₀ f => ?_⟩
  rw [denoteLaw_eq_tsum, wpT_clock_eq_tsum]
  congr 1; funext τ; congr 1; funext σ'
  rw [denoteWeight_fuel hbr B c s f τ hn σ']

end adequacy

/-! ## Markov truncation: what a Caliper time bound says about the clock -/

section markov
variable {S : OSpec ι} {C : CostModel}

/-- **Markov truncation.** The mass of runs that overrun the clock `B` is at most the
expected time over `B + 1`. Proved from Caliper's `wp` algebra alone. -/
theorem wp_clockout_le (I : Impl ι σ w) (c : Stmt ι w) (s : State w) (σ₀ : σ) (B : ℕ) :
    wp S I C c s σ₀ (fun r _ => ind (B < r.2.1)) ≤
      ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) := by
  rw [← wp_const_mul]
  refine wp_mono fun r _ => ?_
  by_cases h : B < r.2.1
  · rw [ind_true h]
    have hB : ((B + 1 : ℕ) : ℝ≥0∞) ≤ (r.2.1 : ℝ≥0∞) := by exact_mod_cast h
    calc (1 : ℝ≥0∞) = ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((B + 1 : ℕ) : ℝ≥0∞) :=
          (ENNReal.inv_mul_cancel (by simp) (by simp)).symm
      _ ≤ _ := by gcongr
  · rw [ind_false h]; exact zero_le

/-- **A Caliper `ProbTriple` makes the clocked run succeed** with probability at least
`1 - T/(B+1)`, with the postcondition. -/
theorem _root_.Caliper.ProbTriple.clock_mass {I : Impl ι σ w} {P Q : State w → σ → Prop}
    {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I C P c Q T D M) {s : State w}
    {σ₀ : σ} (hP : P s σ₀) (B : ℕ) :
    1 - ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * T ≤
      wp S I C c s σ₀ (fun r σ' => ind (r.2.1 ≤ B ∧ Q r.1 σ')) := by
  obtain ⟨h1, h2⟩ := h s σ₀ hP
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) :=
        h1.symm
    _ ≤ wp S I C c s σ₀ (fun r σ' => ind (r.2.1 ≤ B ∧ Q r.1 σ') + ind (B < r.2.1)) := by
        refine wp_mono fun r σ' => ?_
        by_cases hb : r.2.1 ≤ B
        · exact (ind_mono fun hq => ⟨hb, hq.1⟩).trans le_self_add
        · rw [ind_true (show B < r.2.1 by omega)]; exact (ind_le_one _).trans le_add_self
    _ = wp S I C c s σ₀ (fun r σ' => ind (r.2.1 ≤ B ∧ Q r.1 σ')) +
          wp S I C c s σ₀ (fun r _ => ind (B < r.2.1)) := wp_add _ _
    _ ≤ _ := by
        gcongr
        exact (wp_clockout_le I c s σ₀ B).trans (by gcongr)

/-- **The VCVio-side reading of a Caliper bound.** Under a `ProbTriple` with expected time
`T`, the clock-`B` denotation succeeds with the postcondition with probability at least
`1 - T/(B+1)`; with a priced branch, already at fuel `depth c + B + 1`. -/
theorem _root_.Caliper.ProbTriple.denote_success {I : Impl ι σ w} {P Q : State w → σ → Prop}
    {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I C P c Q T D M) {s : State w}
    {σ₀ : σ} (hP : P s σ₀) (B : ℕ) :
    1 - ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * T ≤
      ⨆ n, denoteLaw S C I n B c s σ₀ (fun _ r σ' => ind (Q r.1 σ')) := by
  rw [← adequacy]
  refine (h.clock_mass hP B).trans (le_of_eq ?_)
  refine wpT_congr fun τ r σ' _ => ?_
  by_cases hb : r.2.1 ≤ B <;> by_cases hq : Q r.1 σ' <;> simp [hb, hq]

/-- **The VCVio-side reading of a Caliper bound, at finite fuel.** With a priced branch, fuel
`depth c + B + 1` already gives the Markov bound of `ProbTriple.denote_success`. -/
theorem _root_.Caliper.ProbTriple.denote_success_fuel (hbr : 1 ≤ C.branch) {I : Impl ι σ w}
    {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) {s : State w} {σ₀ : σ} (hP : P s σ₀) (B : ℕ) {n : ℕ}
    (hn : c.depth + B + 1 ≤ n) :
    1 - ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * T ≤ denoteLaw S C I n B c s σ₀ (fun _ r σ' => ind (Q r.1 σ')) := by
  rw [denoteLaw_eq_clock hbr I B c s σ₀ _ hn]
  refine (h.clock_mass hP B).trans (le_of_eq ?_)
  refine wpT_congr fun τ r σ' _ => ?_
  by_cases hb : r.2.1 ≤ B <;> by_cases hq : Q r.1 σ' <;> simp [hb, hq]

/-- **Worst-case bounds make the clock invisible.** If every terminating run from `s` has
time at most `B` (a `TripleD`/`UTriple`-style worst-case bound), the clock-`B` denotation at
fuel `depth c + B + 1` has exactly Caliper's `wpT` as its law. -/
theorem denoteLaw_eq_wpT_of_time_le (hbr : 1 ≤ C.branch) (I : Impl ι σ w) {B : ℕ}
    {c : Stmt ι w} {s : State w}
    (hT : ∀ τ s' t d p, Exec S C c s τ s' t d p → t ≤ B) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) {n : ℕ} (hn : c.depth + B + 1 ≤ n) :
    denoteLaw S C I n B c s σ₀ f = wpT S I C c s σ₀ f := by
  rw [denoteLaw_eq_tsum]
  unfold wpT
  congr 1; funext τ; congr 1; funext σ'
  rw [denoteWeight_fuel hbr B c s f τ hn σ']
  unfold clockWeight
  rcases hr : res S C c s τ with _ | r
  · rfl
  · simp only [ev_some]
    rw [ind_true (hT τ r.1 r.2.1 r.2.2.1 r.2.2.2 (res_eq_some_iff.mp hr)), one_mul]

end markov

end CaliperVCVio
