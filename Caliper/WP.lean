import Caliper.Impl
import Caliper.PMF

/-!
# The terminating-run expectation

The one semantic functional of Caliper's probabilistic layer (design of record
`docs/design/oracles.md` §3). Three layers meet here:

* `Exec` is relational in the answers;
* `res S C c s τ` is the *unique* outcome of the terminating transcript `τ`, if any
  (determinism given the transcript, `Exec.deterministic`);
* `trace I σ₀ τ σ'` is the implementation's weight on `τ`.

`wpT S I C c s σ₀ f = ∑' τ, ∑' σ', trace I σ₀ τ σ' * f τ (res …) σ'` is the expectation of
an observable `f` over terminating runs. The observable may read the transcript (G7: query
counts), the outcome (state, time, net, peak) and the final hidden state. Faults,
divergence and oracle aborts contribute nothing; nothing is conditioned on termination.
`wp` is the transcript-blind special case.

Laws:
* linearity and monotonicity (`wpT_add`, `wpT_const_mul`, `wpT_tsum`, `wpT_mono`);
* **Kraft** (`wpT_one_le_one`): total terminating mass is at most one, for every
  implementation, from `kraft` and `Exec.coherent`;
* **exact sequencing** (`wpT_seq`): an equality, from the chain rule `trace_append` and
  `Exec.prefix_unique`, with no independence or freshness side condition;
* branching, one call (`wp_query`), deterministic code (`wpT_of_trace_eq_one`,
  `wp_of_exec_nil`), and interpreter runs as replay certificates (`wpT_of_run_cert`,
  `wpT_of_run`);
* **time is unobservable** (`wpT_withCostModel`, G10): an observable that ignores time has
  the same expectation under every cost table.

The **runtime law** `runTimePMF` packages the time observable as a PMF on `ℕ∞`: the atom at
`n` is the probability of terminating safely in time `n` (`runTimePMF_coe`), and the atom at
`⊤` is the mass that faults, diverges or aborts (`runTimePMF_top`). Its expectations are
expectations of the time observable plus the `⊤` atom (`runTimePMF_expect`), and a run
that calls no oracle has a point-mass law (`runTimePMF_of_exec_nil`).
-/

open scoped ENNReal

namespace Caliper

variable {ι κ σ ρ : Type} {w : ℕ}

/-! ## The outcome of a transcript -/

/-- The unique outcome of `c` from `s` on the terminating transcript `τ`, or `none` when `τ`
is not a terminating transcript of `c` from `s` (a fault, an ill-shaped answer, a
transcript of the wrong shape, or a prefix of a longer run). -/
noncomputable def res (S : OSpec ι) (C : CostModel) (c : Stmt ι w) (s : State w)
    (τ : Transcript ι w) : Option (Outcome w) := by
  classical
  exact if h : ∃ r : Outcome w, Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2
    then some (Classical.choose h) else none

variable {S : OSpec ι} {C : CostModel}

theorem res_eq_some_iff {c : Stmt ι w} {s : State w} {τ : Transcript ι w} {r : Outcome w} :
    res S C c s τ = some r ↔ Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  classical
  unfold res
  constructor
  · intro h
    split at h
    · cases h; exact Classical.choose_spec ‹∃ r : Outcome w, _›
    · cases h
  · intro he
    have hex : ∃ r : Outcome w, Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2 := ⟨r, he⟩
    rw [dite_eq_left hex]
    obtain ⟨h1, h2, h3, h4⟩ := (Classical.choose_spec hex).deterministic he
    congr 1
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))

theorem res_of_exec {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C c s τ s' t d p) : res S C c s τ = some (s', t, d, p) :=
  res_eq_some_iff.mpr h

theorem res_eq_none_iff {c : Stmt ι w} {s : State w} {τ : Transcript ι w} :
    res S C c s τ = none ↔ ∀ r : Outcome w, ¬ Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  constructor
  · intro h r he; rw [res_eq_some_iff.mpr he] at h; cases h
  · intro h
    cases hr : res S C c s τ with
    | none => rfl
    | some r => exact absurd (res_eq_some_iff.mp hr) (h r)

theorem res_eq_none_iff' {c : Stmt ι w} {s : State w} {τ : Transcript ι w} :
    res S C c s τ = none ↔ ∀ s' t d p, ¬ Exec S C c s τ s' t d p :=
  res_eq_none_iff.trans
    ⟨fun h s' t d p => h (s', t, d, p), fun h r => h r.1 r.2.1 r.2.2.1 r.2.2.2⟩

/-- Evaluate an observable on an optional outcome; no outcome contributes zero. -/
def ev (o : Option (Outcome w)) (f : Outcome w → ℝ≥0∞) : ℝ≥0∞ := o.elim 0 f

@[simp] theorem ev_none (f : Outcome w → ℝ≥0∞) : ev none f = 0 := rfl
@[simp] theorem ev_some (r : Outcome w) (f : Outcome w → ℝ≥0∞) : ev (some r) f = f r := rfl

theorem ev_tsum {β : Type*} (o : Option (Outcome w)) (g : Outcome w → β → ℝ≥0∞) :
    ev o (fun r => ∑' b, g r b) = ∑' b, ev o (fun r => g r b) := by
  cases o <;> simp [ev]

theorem ev_mul (o : Option (Outcome w)) (a : ℝ≥0∞) (g : Outcome w → ℝ≥0∞) :
    ev o (fun r => a * g r) = a * ev o g := by
  cases o <;> simp [ev]

theorem ev_add (o : Option (Outcome w)) (f g : Outcome w → ℝ≥0∞) :
    ev o (fun r => f r + g r) = ev o f + ev o g := by
  cases o <;> simp [ev]

theorem ev_mono (o : Option (Outcome w)) {f g : Outcome w → ℝ≥0∞} (h : ∀ r, f r ≤ g r) :
    ev o f ≤ ev o g := by
  cases o <;> simp [ev, h]

theorem ev_ne_zero {o : Option (Outcome w)} {g : Outcome w → ℝ≥0∞} (h : ev o g ≠ 0) :
    ∃ r, o = some r ∧ g r ≠ 0 := by
  cases o with
  | none => exact absurd rfl h
  | some r => exact ⟨r, rfl, h⟩

/-! ## The functional -/

/-- **The one semantic functional.** The expectation of the observable `f` (which may read
the transcript, the outcome and the final hidden state) over terminating runs: a countable
sum over transcripts and final hidden states of the transcript weight. Faults, divergence
and oracle aborts contribute nothing; nothing is conditioned on termination. -/
noncomputable def wpT (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' τ, ∑' σ', trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => f τ r σ')

/-- The transcript-blind functional. -/
noncomputable abbrev wp (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) : ℝ≥0∞ :=
  wpT S I C c s σ₀ (fun _ r σ' => f r σ')

section algebra

variable {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ : σ}

theorem wpT_mono {f g : Transcript ι w → Outcome w → σ → ℝ≥0∞}
    (h : ∀ τ r σ', f τ r σ' ≤ g τ r σ') : wpT S I C c s σ₀ f ≤ wpT S I C c s σ₀ g := by
  unfold wpT
  refine tsum_le_tsum fun τ => tsum_le_tsum fun σ' => ?_
  gcongr
  exact ev_mono _ fun r => h τ r σ'

/-- The observable matters only on actual runs. -/
theorem wpT_congr {f f' : Transcript ι w → Outcome w → σ → ℝ≥0∞}
    (h : ∀ τ r σ', Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2 → f τ r σ' = f' τ r σ') :
    wpT S I C c s σ₀ f = wpT S I C c s σ₀ f' := by
  unfold wpT
  congr 1; funext τ; congr 1; funext σ'
  cases hr : res S C c s τ with
  | none => rfl
  | some r => simp only [ev_some]; exact congrArg _ (h τ r σ' (res_eq_some_iff.mp hr))

/-- Monotonicity on the support: the observables need only be compared on actual runs
that the implementation produces with positive weight. -/
theorem wpT_mono_support {f g : Transcript ι w → Outcome w → σ → ℝ≥0∞}
    (h : ∀ τ r σ', Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2 → trace I σ₀ τ σ' ≠ 0 →
      f τ r σ' ≤ g τ r σ') :
    wpT S I C c s σ₀ f ≤ wpT S I C c s σ₀ g := by
  unfold wpT
  refine tsum_le_tsum fun τ => tsum_le_tsum fun σ' => ?_
  by_cases ht : trace I σ₀ τ σ' = 0
  · simp [ht]
  cases hr : res S C c s τ with
  | none => simp
  | some r =>
    simp only [ev_some]
    gcongr
    exact h τ r σ' (res_eq_some_iff.mp hr) ht

theorem wp_mono {f g : Outcome w → σ → ℝ≥0∞} (h : ∀ r σ', f r σ' ≤ g r σ') :
    wp S I C c s σ₀ f ≤ wp S I C c s σ₀ g :=
  wpT_mono fun _ r σ' => h r σ'

theorem wpT_add (f g : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => f τ r σ' + g τ r σ') =
      wpT S I C c s σ₀ f + wpT S I C c s σ₀ g := by
  unfold wpT
  rw [← tsum_add]
  congr 1; funext τ
  rw [← tsum_add]
  congr 1; funext σ'
  rw [ev_add, mul_add]

theorem wp_add (f g : Outcome w → σ → ℝ≥0∞) :
    wp S I C c s σ₀ (fun r σ' => f r σ' + g r σ') = wp S I C c s σ₀ f + wp S I C c s σ₀ g :=
  wpT_add (fun _ r σ' => f r σ') (fun _ r σ' => g r σ')

theorem wpT_const_mul (a : ℝ≥0∞) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => a * f τ r σ') = a * wpT S I C c s σ₀ f := by
  unfold wpT
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext τ
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext σ'
  rw [ev_mul]; ring

theorem wp_const_mul (a : ℝ≥0∞) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C c s σ₀ (fun r σ' => a * f r σ') = a * wp S I C c s σ₀ f :=
  wpT_const_mul a (fun _ r σ' => f r σ')

/-- `wpT` commutes with countable sums of observables. -/
theorem wpT_tsum {α : Type*} (g : α → Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => ∑' a, g a τ r σ') = ∑' a, wpT S I C c s σ₀ (g a) := by
  unfold wpT
  simp_rw [ev_tsum, ← ENNReal.tsum_mul_left]
  calc ∑' τ, ∑' σ', ∑' a, trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => g a τ r σ')
      = ∑' τ, ∑' a, ∑' σ', trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => g a τ r σ') := by
        congr 1; funext τ; exact tsum_comm
    _ = _ := tsum_comm

theorem wp_tsum {α : Type*} (g : α → Outcome w → σ → ℝ≥0∞) :
    wp S I C c s σ₀ (fun r σ' => ∑' a, g a r σ') = ∑' a, wp S I C c s σ₀ (g a) :=
  wpT_tsum (fun a _ r σ' => g a r σ')

/-- The terminating transcripts of a program from a fixed state form a strategy set. -/
theorem stratSet_terminating (S : OSpec ι) (C : CostModel) (c : Stmt ι w) (s : State w) :
    StratSet {τ : Transcript ι w | res S C c s τ ≠ none} := by
  intro τ₁ h₁ τ₂ h₂
  obtain ⟨r₁, hr₁⟩ := Option.ne_none_iff_exists'.mp h₁
  obtain ⟨r₂, hr₂⟩ := Option.ne_none_iff_exists'.mp h₂
  exact ((res_eq_some_iff.mp hr₁).coherent (res_eq_some_iff.mp hr₂)).mono fun _ => rfl

/-- **Kraft inequality for programs.** The total terminating mass is at most one, for every
implementation: the terminating transcripts form a strategy set (`Exec.coherent`), and
`kraft` bounds the likelihoods over one. Aborts only lower the mass. -/
theorem wpT_one_le_one : wpT S I C c s σ₀ (fun _ _ _ => 1) ≤ 1 := by
  classical
  let T : Set (Transcript ι w) := {τ | res S C c s τ ≠ none}
  have heq : wpT S I C c s σ₀ (fun _ _ _ => 1) = ∑' τ, T.indicator (lik I σ₀) τ := by
    unfold wpT
    congr 1; funext τ
    cases hr : res S C c s τ with
    | none => simp [T, hr]
    | some r =>
      rw [Set.indicator_of_mem (show τ ∈ T by simp [T, hr])]
      simp [lik]
  rw [heq]
  exact kraft I (stratSet_terminating S C c s) σ₀

theorem wp_one_le_one : wp S I C c s σ₀ (fun _ _ => 1) ≤ 1 := wpT_one_le_one

theorem wpT_le_one {f : Transcript ι w → Outcome w → σ → ℝ≥0∞}
    (hf : ∀ τ r σ', f τ r σ' ≤ 1) : wpT S I C c s σ₀ f ≤ 1 :=
  (wpT_mono hf).trans wpT_one_le_one

theorem wp_le_one {f : Outcome w → σ → ℝ≥0∞} (hf : ∀ r σ', f r σ' ≤ 1) :
    wp S I C c s σ₀ f ≤ 1 :=
  wpT_le_one fun _ r σ' => hf r σ'

theorem wpT_const_le (a : ℝ≥0∞) : wpT S I C c s σ₀ (fun _ _ _ => a) ≤ a := by
  have h := wpT_const_mul (S := S) (I := I) (C := C) (c := c) (s := s) (σ₀ := σ₀) a
    (fun _ _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  calc a * wpT S I C c s σ₀ (fun _ _ _ => 1) ≤ a * 1 := by gcongr; exact wpT_one_le_one
    _ = a := mul_one a

theorem wp_const_le (a : ℝ≥0∞) : wp S I C c s σ₀ (fun _ _ => a) ≤ a := wpT_const_le a

/-- If a property has mass one, its complement has mass zero (Kraft). -/
theorem wpT_ind_compl_eq_zero {G : Transcript ι w → Outcome w → σ → Prop}
    (h : wpT S I C c s σ₀ (fun τ r σ' => ind (G τ r σ')) = 1) :
    wpT S I C c s σ₀ (fun τ r σ' => ind (¬ G τ r σ')) = 0 := by
  classical
  have hsum : wpT S I C c s σ₀ (fun τ r σ' => ind (G τ r σ')) +
      wpT S I C c s σ₀ (fun τ r σ' => ind (¬ G τ r σ')) ≤ 1 := by
    rw [← wpT_add]
    apply wpT_le_one
    intro τ r σ'
    by_cases hg : G τ r σ' <;> simp [hg]
  rw [h] at hsum
  have : (1 : ℝ≥0∞) + wpT S I C c s σ₀ (fun τ r σ' => ind (¬ G τ r σ')) ≤ 1 + 0 := by
    simpa using hsum
  exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this) zero_le

theorem wp_ind_compl_eq_zero {G : Outcome w → σ → Prop}
    (h : wp S I C c s σ₀ (fun r σ' => ind (G r σ')) = 1) :
    wp S I C c s σ₀ (fun r σ' => ind (¬ G r σ')) = 0 :=
  wpT_ind_compl_eq_zero (G := fun _ r σ' => G r σ') h

end algebra

/-! ## Sequencing -/

/-- Outcome of a sequential composition: Caliper's `seq` arithmetic. -/
def seqOut (r₁ r₂ : Outcome w) : Outcome w :=
  (r₂.1, r₁.2.1 + r₂.2.1, r₁.2.2.1 + r₂.2.2.1, max r₁.2.2.2 (r₁.2.2.1 + r₂.2.2.2))

/-- **Exact sequencing law**, the program-level chain rule. Step 1 is `trace_append`;
step 2 reindexes transcript pairs `(τ₁, τ₂)` by `τ₁ ++ τ₂`, a bijection onto the terminating
transcripts of `c₁ ;; c₂` by `Exec.prefix_unique`. It holds for every implementation, with
no freshness or independence side condition. -/
theorem wpT_seq (I : Impl ι σ w) (c₁ c₂ : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.seq c₁ c₂) s σ₀ f =
      wpT S I C c₁ s σ₀ (fun τ₁ r₁ σ₁ =>
        wpT S I C c₂ r₁.1 σ₁ (fun τ₂ r₂ σ₂ => f (τ₁ ++ τ₂) (seqOut r₁ r₂) σ₂)) := by
  classical
  let G : Transcript ι w → Transcript ι w → σ → ℝ≥0∞ := fun τ₁ τ₂ σ₂ =>
    ev (res S C c₁ s τ₁) (fun r₁ =>
      ev (res S C c₂ r₁.1 τ₂) (fun r₂ => f (τ₁ ++ τ₂) (seqOut r₁ r₂) σ₂))
  let F : Transcript ι w → Transcript ι w → ℝ≥0∞ := fun τ₁ τ₂ =>
    ∑' σ₂, trace I σ₀ (τ₁ ++ τ₂) σ₂ * G τ₁ τ₂ σ₂
  let L : Transcript ι w → ℝ≥0∞ := fun τ =>
    ∑' σ₂, trace I σ₀ τ σ₂ * ev (res S C (.seq c₁ c₂) s τ) (fun r => f τ r σ₂)
  -- Step 1: the right-hand side as a double sum over transcript pairs (chain rule).
  have hR : wpT S I C c₁ s σ₀ (fun τ₁ r₁ σ₁ =>
      wpT S I C c₂ r₁.1 σ₁ (fun τ₂ r₂ σ₂ => f (τ₁ ++ τ₂) (seqOut r₁ r₂) σ₂)) =
      ∑' τ₁, ∑' τ₂, F τ₁ τ₂ := by
    unfold wpT
    congr 1; funext τ₁
    have h1 : ∀ σ₁, trace I σ₀ τ₁ σ₁ * ev (res S C c₁ s τ₁) (fun r₁ => ∑' τ₂, ∑' σ₂,
        trace I σ₁ τ₂ σ₂ * ev (res S C c₂ r₁.1 τ₂)
          (fun r₂ => f (τ₁ ++ τ₂) (seqOut r₁ r₂) σ₂)) =
        ∑' τ₂, ∑' σ₂, trace I σ₀ τ₁ σ₁ * trace I σ₁ τ₂ σ₂ * G τ₁ τ₂ σ₂ := by
      intro σ₁
      rw [ev_tsum, ← ENNReal.tsum_mul_left]
      congr 1; funext τ₂
      rw [ev_tsum, ← ENNReal.tsum_mul_left]
      congr 1; funext σ₂
      rw [ev_mul, mul_assoc]
    simp_rw [h1]
    rw [tsum_comm]
    congr 1; funext τ₂
    rw [tsum_comm]
    congr 1; funext σ₂
    rw [ENNReal.tsum_mul_right, ← trace_append]
  -- Step 2: reindex pairs `(τ₁, τ₂)` with nonzero weight by `τ₁ ++ τ₂`.
  have hsupp : ∀ τ₁ τ₂, F τ₁ τ₂ ≠ 0 →
      ∃ r₁ r₂, res S C c₁ s τ₁ = some r₁ ∧ res S C c₂ r₁.1 τ₂ = some r₂ := by
    intro τ₁ τ₂ h
    obtain ⟨σ₂, hσ⟩ : ∃ σ₂, trace I σ₀ (τ₁ ++ τ₂) σ₂ * G τ₁ τ₂ σ₂ ≠ 0 := by
      by_contra hc; push Not at hc; exact h (tsum_eq_zero_iff.mpr hc)
    obtain ⟨r₁, hr₁, hg⟩ := ev_ne_zero (right_ne_zero_of_mul hσ)
    obtain ⟨r₂, hr₂, -⟩ := ev_ne_zero hg
    exact ⟨r₁, r₂, hr₁, hr₂⟩
  have hval : ∀ τ₁ τ₂ r₁ r₂, res S C c₁ s τ₁ = some r₁ → res S C c₂ r₁.1 τ₂ = some r₂ →
      L (τ₁ ++ τ₂) = F τ₁ τ₂ := by
    intro τ₁ τ₂ r₁ r₂ h₁ h₂
    have h12 : res S C (.seq c₁ c₂) s (τ₁ ++ τ₂) = some (seqOut r₁ r₂) :=
      res_eq_some_iff.mpr (.seq (res_eq_some_iff.mp h₁) (res_eq_some_iff.mp h₂))
    simp only [L, F, G, h12, h₁, h₂, ev, Option.elim]
  rw [hR, ← tsum_prod (f := F)]
  unfold wpT
  show (∑' τ, L τ) = _
  refine tsum_eq_tsum_of_ne_zero_bij (f := L)
    (g := fun p : Transcript ι w × Transcript ι w => F p.1 p.2)
    (fun x => x.1.1 ++ x.1.2) ?_ ?_ ?_
  · rintro ⟨⟨τ₁, τ₂⟩, hx⟩ ⟨⟨τ₁', τ₂'⟩, hy⟩ hxy
    obtain ⟨r₁, r₂, h₁, -⟩ := hsupp _ _ hx
    obtain ⟨r₁', r₂', h₁', -⟩ := hsupp _ _ hy
    have e := (res_eq_some_iff.mp h₁).prefix_unique (res_eq_some_iff.mp h₁') hxy
    obtain rfl := e.1
    have : τ₂ = τ₂' := List.append_cancel_left hxy
    subst this
    rfl
  · intro τ hτ
    cases hr : res S C (.seq c₁ c₂) s τ with
    | none => exact absurd (by simp [L, hr]) hτ
    | some r =>
      obtain ⟨s', t, d, p⟩ := r
      have he := res_eq_some_iff.mp hr
      cases he with
      | @seq _ _ _ s₁ _ τ₁ τ₂ t₁ d₁ p₁ t₂ d₂ p₂ he₁ he₂ =>
        have h₁ : res S C c₁ s τ₁ = some (s₁, t₁, d₁, p₁) := res_eq_some_iff.mpr he₁
        have h₂ : res S C c₂ s₁ τ₂ = some (s', t₂, d₂, p₂) := res_eq_some_iff.mpr he₂
        refine ⟨⟨(τ₁, τ₂), ?_⟩, rfl⟩
        show F τ₁ τ₂ ≠ 0
        rw [← hval τ₁ τ₂ _ _ h₁ h₂]
        exact hτ
  · rintro ⟨⟨τ₁, τ₂⟩, hx⟩
    obtain ⟨r₁, r₂, h₁, h₂⟩ := hsupp _ _ hx
    exact hval τ₁ τ₂ r₁ r₂ h₁ h₂

/-- The sequencing law for transcript-blind observables. -/
theorem wp_seq (I : Impl ι σ w) (c₁ c₂ : Stmt ι w) (s : State w) (σ₀ : σ)
    (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.seq c₁ c₂) s σ₀ f =
      wp S I C c₁ s σ₀ (fun r₁ σ₁ => wp S I C c₂ r₁.1 σ₁ (fun r₂ σ₂ => f (seqOut r₁ r₂) σ₂)) :=
  wpT_seq I c₁ c₂ s σ₀ (fun _ r σ' => f r σ')

/-! ## Branching -/

theorem res_ifNZ_false {c : Reg} {a b : Stmt ι w} {s : State w} (hz : s.regs c = 0)
    (τ : Transcript ι w) :
    res S C (.ifNZ c a b) s τ = (res S C b s τ).map (fun r => (r.1, C.branch + r.2.1, r.2.2)) := by
  cases h : res S C b s τ with
  | some r => exact res_eq_some_iff.mpr (.ifNZ_false hz (res_eq_some_iff.mp h))
  | none =>
    refine res_eq_none_iff'.mpr fun s' t d p he => ?_
    cases he with
    | ifNZ_true h' _ => exact h' hz
    | ifNZ_false _ he' => exact res_eq_none_iff'.mp h _ _ _ _ he'

theorem res_ifNZ_true {c : Reg} {a b : Stmt ι w} {s : State w} (hz : s.regs c ≠ 0)
    (τ : Transcript ι w) :
    res S C (.ifNZ c a b) s τ = (res S C a s τ).map (fun r => (r.1, C.branch + r.2.1, r.2.2)) := by
  cases h : res S C a s τ with
  | some r => exact res_eq_some_iff.mpr (.ifNZ_true hz (res_eq_some_iff.mp h))
  | none =>
    refine res_eq_none_iff'.mpr fun s' t d p he => ?_
    cases he with
    | ifNZ_true _ he' => exact res_eq_none_iff'.mp h _ _ _ _ he'
    | ifNZ_false h' _ => exact hz h'

theorem wpT_ifNZ_false {I : Impl ι σ w} {c : Reg} {a b : Stmt ι w} {s : State w} {σ₀ : σ}
    (hz : s.regs c = 0) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.ifNZ c a b) s σ₀ f =
      wpT S I C b s σ₀ (fun τ r σ' => f τ (r.1, C.branch + r.2.1, r.2.2) σ') := by
  unfold wpT
  congr 1; funext τ; congr 1; funext σ'
  rw [res_ifNZ_false hz]
  cases res S C b s τ <;> rfl

theorem wpT_ifNZ_true {I : Impl ι σ w} {c : Reg} {a b : Stmt ι w} {s : State w} {σ₀ : σ}
    (hz : s.regs c ≠ 0) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.ifNZ c a b) s σ₀ f =
      wpT S I C a s σ₀ (fun τ r σ' => f τ (r.1, C.branch + r.2.1, r.2.2) σ') := by
  unfold wpT
  congr 1; funext τ; congr 1; funext σ'
  rw [res_ifNZ_true hz]
  cases res S C a s τ <;> rfl

theorem wp_ifNZ_false {I : Impl ι σ w} {c : Reg} {a b : Stmt ι w} {s : State w} {σ₀ : σ}
    (hz : s.regs c = 0) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.ifNZ c a b) s σ₀ f =
      wp S I C b s σ₀ (fun r σ' => f (r.1, C.branch + r.2.1, r.2.2) σ') :=
  wpT_ifNZ_false hz (fun _ r σ' => f r σ')

theorem wp_ifNZ_true {I : Impl ι σ w} {c : Reg} {a b : Stmt ι w} {s : State w} {σ₀ : σ}
    (hz : s.regs c ≠ 0) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.ifNZ c a b) s σ₀ f =
      wp S I C a s σ₀ (fun r σ' => f (r.1, C.branch + r.2.1, r.2.2) σ') :=
  wpT_ifNZ_true hz (fun _ r σ' => f r σ')

/-! ## One call -/

open Classical in
/-- The outcome of a single call, as a function of the answer: it terminates exactly on a
well-shaped call site and a well-shaped answer (G1). -/
theorem res_query {o : ι} {dsts args : List Reg} {s : State w} (a : List (Word w)) :
    res S C (.query o dsts args) s [⟨o, args.map s.regs, a⟩] =
      if args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧ a.length = S.cod o
      then some (s.setRegs dsts a, 1, 0, 0) else none := by
  split
  · rename_i h
    obtain ⟨ha, hd, hn, hans⟩ := h
    exact res_eq_some_iff.mpr (.query ha hd hn hans)
  · rename_i h
    refine res_eq_none_iff.mpr fun ⟨s', t, d, p⟩ he => h ?_
    obtain ⟨ha, hd, hn, ans, hans, hτ, -⟩ := Exec.query_iff.mp he
    simp only [List.cons.injEq, Query.mk.injEq, true_and, and_true] at hτ
    exact ⟨ha, hd, hn, hτ ▸ hans⟩

theorem res_query_support {o : ι} {dsts args : List Reg} {s : State w} {τ : Transcript ι w}
    (h : res S C (.query o dsts args) s τ ≠ none) :
    τ ∈ Set.range (fun a : List (Word w) => [(⟨o, args.map s.regs, a⟩ : Query ι w)]) := by
  cases hr : res S C (.query o dsts args) s τ with
  | none => exact absurd hr h
  | some r =>
    obtain ⟨ha, hd, hn, ans, hans, rfl, -⟩ := Exec.query_iff.mp (res_eq_some_iff.mp hr)
    exact ⟨ans, rfl⟩

open Classical in
/-- **The query law** (transcript-aware form): a single call is the implementation's
answer distribution, restricted to well-shaped call sites and answers. -/
theorem wpT_query (I : Impl ι σ w) (o : ι) (dsts args : List Reg) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.query o dsts args) s σ₀ f =
      ∑' a, ∑' σ', I o (args.map s.regs) σ₀ (some (a, σ')) *
        (if args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧ a.length = S.cod o
          then f [⟨o, args.map s.regs, a⟩] (s.setRegs dsts a, 1, 0, 0) σ' else 0) := by
  unfold wpT
  let g : List (Word w) → Transcript ι w := fun a => [⟨o, args.map s.regs, a⟩]
  have hg : Function.Injective g := by
    intro a b h
    simp only [g, List.cons.injEq, Query.mk.injEq, and_true, true_and] at h
    exact h
  rw [← hg.tsum_eq]
  · congr 1; funext a
    congr 1; funext σ'
    simp only [g, trace_singleton, res_query]
    split <;> simp
  · intro τ hτ
    apply res_query_support (S := S) (C := C) (o := o) (dsts := dsts) (args := args) (s := s)
    intro hn
    apply hτ
    simp [hn]

open Classical in
/-- **The query law** at a well-shaped call site: the expectation is a sum over the
implementation's proper answers of the right length. -/
theorem wp_query (I : Impl ι σ w) {o : ι} {dsts args : List Reg} (s : State w) (σ₀ : σ)
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.query o dsts args) s σ₀ f =
      ∑' a, ∑' σ', I o (args.map s.regs) σ₀ (some (a, σ')) *
        (if a.length = S.cod o then f (s.setRegs dsts a, 1, 0, 0) σ' else 0) := by
  rw [wp, wpT_query]
  congr 1; funext a; congr 1; funext σ'
  simp only [ha, hd, hn, true_and]

/-! ## Deterministic runs -/

/-- If a terminating transcript has weight one, the expectation collapses to a point
evaluation: by Kraft, every other (transcript, final state) pair has weight zero. This is the
probability-layer face of a deterministic implementation (`trace_toImpl`). -/
theorem wpT_of_trace_eq_one {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ σ' : σ}
    {τ : Transcript ι w} {r : Outcome w} (he : Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2)
    (ht : trace I σ₀ τ σ' = 1) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ f = f τ r σ' := by
  classical
  have hr : res S C c s τ = some r := res_eq_some_iff.mpr he
  let g : Transcript ι w × σ → ℝ≥0∞ := fun x => trace I σ₀ x.1 x.2 *
    ev (res S C c s x.1) (fun _ => 1)
  have hg : ∑' x, g x ≤ 1 := by
    have h1 := wpT_one_le_one (S := S) (I := I) (C := C) (c := c) (s := s) (σ₀ := σ₀)
    unfold wpT at h1
    rwa [← tsum_prod' (f := g)] at h1
  have hg₀ : g (τ, σ') = 1 := by simp [g, ht, hr]
  have hzero : ∀ x, x ≠ (τ, σ') → g x = 0 := by
    intro x hx
    have hle := (sum_le_tsum {(τ, σ'), x} : ∑ y ∈ {(τ, σ'), x}, g y ≤ ∑' y, g y).trans hg
    rw [Finset.sum_pair (Ne.symm hx), hg₀] at hle
    have : (1 : ℝ≥0∞) + g x ≤ 1 + 0 := by simpa using hle
    exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this) zero_le
  unfold wpT
  rw [← tsum_prod' (f := fun x : Transcript ι w × σ =>
    trace I σ₀ x.1 x.2 * ev (res S C c s x.1) (fun r => f x.1 r x.2))]
  rw [tsum_eq_single (τ, σ')]
  · simp [ht, hr]
  · intro x hx
    have h0 := hzero x hx
    simp only [g, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · simp [h0]
    · cases hx' : res S C c s x.1 with
      | none => simp
      | some r' => simp [hx'] at h0

/-- A run on the empty transcript is the only terminating run (by prefix uniqueness), so
the expectation collapses to a point evaluation with the hidden state untouched. -/
theorem wpT_of_exec_nil {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ : σ}
    {r : Outcome w} (he : Exec S C c s [] r.1 r.2.1 r.2.2.1 r.2.2.2)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) : wpT S I C c s σ₀ f = f [] r σ₀ :=
  wpT_of_trace_eq_one he (trace_nil_self I σ₀) f

theorem wp_of_exec_nil {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ : σ}
    {r : Outcome w} (he : Exec S C c s [] r.1 r.2.1 r.2.2.1 r.2.2.2)
    (f : Outcome w → σ → ℝ≥0∞) : wp S I C c s σ₀ f = f r σ₀ :=
  wpT_of_exec_nil he _

/-! ## Interpreter certificates

`Exec` mentions no implementation, so a transcript recorded by the interpreter `run`
certifies the run under every implementation that gives it weight one: the interpreter can
be run against a reference implementation and its transcript checked against another. -/

/-- The outcome `res` of the recorded transcript is the interpreter's result. -/
theorem res_of_run {ρ : Type} {H : DImpl ι ρ w} {f : ℕ} {c : Stmt ι w} {s s' : State w}
    {st st' : ρ} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p)) :
    res S C c s τ = some (s', t, d, p) :=
  res_of_exec (run_sound f h).1

/-- **Replay certificate.** A transcript recorded against `H` certifies the run under any
implementation `I` giving it weight one: `wpT` against `I` is the point evaluation at the
interpreter's outcome. `I` need not be `H`. -/
theorem wpT_of_run_cert {ρ : Type} {H : DImpl ι ρ w} {I : Impl ι σ w} {f : ℕ} {c : Stmt ι w}
    {s s' : State w} {st st' : ρ} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p)) {σ₀ σ₁ : σ}
    (ht : trace I σ₀ τ σ₁ = 1) (g : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ g = g τ (s', t, d, p) σ₁ :=
  wpT_of_trace_eq_one (r := (s', t, d, p)) (run_sound f h).1 ht g

/-- Against the interpreter's own implementation, `wpT` is the point evaluation at the
interpreter's result. -/
theorem wpT_of_run {H : DImpl ι σ w} {f : ℕ} {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p))
    (g : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S H.toImpl C c s st g = g τ (s', t, d, p) st' :=
  wpT_of_run_cert h ((trace_toImpl_eq_one_iff H st st' τ).mpr (run_sound f h).2) g

/-- The expectation of `skip`. -/
theorem wpT_skip (I : Impl ι σ w) (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C .skip s σ₀ f = f [] (s, 0, 0, 0) σ₀ :=
  wpT_of_exec_nil (r := (s, 0, 0, 0)) .skip f

/-! ## Time is unobservable -/

/-- Repricing changes only the time component of an outcome. -/
theorem res_withCostModel (C C' : CostModel) (c : Stmt ι w) (s : State w) (τ : Transcript ι w) :
    (res S C c s τ).map (fun r => (r.1, r.2.2)) = (res S C' c s τ).map (fun r => (r.1, r.2.2)) := by
  cases h : res S C c s τ with
  | none =>
    cases h' : res S C' c s τ with
    | none => rfl
    | some r' =>
      obtain ⟨t, ht⟩ := (res_eq_some_iff.mp h').withCostModel C
      rw [res_of_exec ht] at h
      cases h
  | some r =>
    obtain ⟨t, ht⟩ := (res_eq_some_iff.mp h).withCostModel C'
    rw [res_of_exec ht]
    rfl

/-- **Time is invisible to programs and oracles (G10).** An observable that ignores elapsed
time (it may read the transcript, the final state, both memory costs and the hidden state)
has the same expectation under every cost table. Implementations take no time and no
cost table, so they cannot observe it either. -/
theorem wpT_withCostModel (I : Impl ι σ w) (C C' : CostModel) (c : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : Transcript ι w → State w → ℤ → ℤ → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => f τ r.1 r.2.2.1 r.2.2.2 σ') =
      wpT S I C' c s σ₀ (fun τ r σ' => f τ r.1 r.2.2.1 r.2.2.2 σ') := by
  unfold wpT
  congr 1; funext τ; congr 1; funext σ'
  congr 1
  have key : ∀ o : Option (Outcome w), ev o (fun r => f τ r.1 r.2.2.1 r.2.2.2 σ') =
      (o.map (fun r => (r.1, r.2.2))).elim 0 (fun x => f τ x.1 x.2.1 x.2.2 σ') := by
    intro o; cases o <;> rfl
  rw [key, key, res_withCostModel C C']

/-- `wpT_withCostModel` for transcript-blind observables. -/
theorem wp_withCostModel (I : Impl ι σ w) (C C' : CostModel) (c : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : State w → ℤ → ℤ → σ → ℝ≥0∞) :
    wp S I C c s σ₀ (fun r σ' => f r.1 r.2.2.1 r.2.2.2 σ') =
      wp S I C' c s σ₀ (fun r σ' => f r.1 r.2.2.1 r.2.2.2 σ') :=
  wpT_withCostModel I C C' c s σ₀ (fun _ s' d p σ' => f s' d p σ')

/-! ## The runtime law -/

/-- The point indicators on `ℕ∞` sum to one. -/
theorem tsum_ind_coe_eq (n : ℕ) : ∑' t : ℕ∞, ind ((n : ℕ∞) = t) = 1 := by
  rw [tsum_eq_single (n : ℕ∞)]
  · exact ind_true rfl
  · intro t ht
    exact ind_false (Ne.symm ht)

/-- **The law of the running time**, as a PMF on `ℕ∞`: the atom at `n` is the probability of
terminating safely in time `n`; the atom at `⊤` collects the mass that faults, diverges or
aborts. Nothing is conditioned on termination. -/
noncomputable def runTimePMF (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (c : Stmt ι w)
    (s : State w) (σ₀ : σ) : PMF ℕ∞ :=
  ⟨fun t => wp S I C c s σ₀ (fun o _ => ind ((o.2.1 : ℕ∞) = t)) +
      if t = ⊤ then 1 - wp S I C c s σ₀ (fun _ _ => 1) else 0, by
    rw [CompleteLattice.summable.hasSum_iff, tsum_add, ← wp_tsum, tsum_ite_eq]
    simp_rw [tsum_ind_coe_eq]
    exact add_tsub_cancel_of_le wp_one_le_one⟩

section runTime

variable {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ : σ}

theorem runTimePMF_apply (t : ℕ∞) :
    runTimePMF S I C c s σ₀ t = wp S I C c s σ₀ (fun o _ => ind ((o.2.1 : ℕ∞) = t)) +
      if t = ⊤ then 1 - wp S I C c s σ₀ (fun _ _ => 1) else 0 := rfl

/-- A finite atom is the probability of terminating safely in exactly that time. -/
theorem runTimePMF_coe (n : ℕ) :
    runTimePMF S I C c s σ₀ n = wp S I C c s σ₀ (fun o _ => ind (o.2.1 = n)) := by
  rw [runTimePMF_apply, ite_eq_right (ENat.natCast_ne_top n), add_zero]
  simp only [Nat.cast_inj]

/-- The atom at `⊤` is the mass that does not terminate safely. -/
theorem runTimePMF_top :
    runTimePMF S I C c s σ₀ ⊤ = 1 - wp S I C c s σ₀ (fun _ _ => 1) := by
  rw [runTimePMF_apply, ite_eq_left rfl]
  have h0 : wp S I C c s σ₀ (fun o _ => ind ((o.2.1 : ℕ∞) = ⊤)) = 0 := by
    have : (fun (o : Outcome w) (_ : σ) => ind ((o.2.1 : ℕ∞) = ⊤)) = fun _ _ => 0 := by
      funext o _; exact ind_false (ENat.natCast_ne_top _)
    rw [this]
    exact le_antisymm (wp_const_le 0) zero_le
  rw [h0, zero_add]

/-- Zero mass at `⊤` is exactly almost-sure safe termination. -/
theorem runTimePMF_top_eq_zero_iff :
    runTimePMF S I C c s σ₀ ⊤ = 0 ↔ wp S I C c s σ₀ (fun _ _ => 1) = 1 := by
  rw [runTimePMF_top, tsub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm wp_one_le_one h, fun h => h.ge⟩

/-- **Expectations of the runtime law**: the expectation of the observable on the time of
terminating runs, plus the `⊤` atom's contribution. -/
theorem runTimePMF_expect (f : ℕ∞ → ℝ≥0∞) :
    (runTimePMF S I C c s σ₀).expect f =
      wp S I C c s σ₀ (fun o _ => f o.2.1) + (1 - wp S I C c s σ₀ (fun _ _ => 1)) * f ⊤ := by
  classical
  unfold PMF.expect
  simp only [runTimePMF_apply, add_mul, ite_mul, zero_mul]
  rw [tsum_add, tsum_ite_eq]
  congr 1
  simp_rw [mul_comm _ (f _), ← wp_const_mul]
  rw [← wp_tsum]
  congr 1; funext o _
  rw [tsum_eq_single (o.2.1 : ℕ∞)]
  · rw [ind_true rfl, mul_one]
  · intro t ht
    rw [ind_false (Ne.symm ht), mul_zero]

/-- A run time that is certain gives a point-mass runtime law. -/
theorem runTimePMF_eq_pure {n : ℕ} (h : wp S I C c s σ₀ (fun o _ => ind (o.2.1 = n)) = 1) :
    runTimePMF S I C c s σ₀ = PMF.pure (n : ℕ∞) :=
  PMF.eq_pure_of_apply_eq_one (by rw [runTimePMF_coe, h])

/-- A program with no terminating run has all its mass at `⊤`. -/
theorem runTimePMF_eq_pure_top (h : wp S I C c s σ₀ (fun _ _ => 1) = 0) :
    runTimePMF S I C c s σ₀ = PMF.pure ⊤ :=
  PMF.eq_pure_of_apply_eq_one (by rw [runTimePMF_top, h, tsub_zero])

/-- A run that calls no oracle fixes the runtime law, whatever the implementation. -/
theorem runTimePMF_of_exec_nil {s' : State w} {t : ℕ} {d p : ℤ}
    (he : Exec S C c s [] s' t d p) : runTimePMF S I C c s σ₀ = PMF.pure (t : ℕ∞) :=
  runTimePMF_eq_pure (by rw [wp_of_exec_nil (r := (s', t, d, p)) he]; exact ind_true rfl)

end runTime

end Caliper
