import Caliper.ProbTriple

/-!
# Counting calls

What a run's transcript says about its oracle use (design of record `docs/design/oracles.md`
§7, G7). Every call costs exactly one time unit and nothing else: oracles are
computationally magic, so what they compute and the state they keep are not accounted. What
is accounted is the number of calls.

* **Query counts.** `queries o τ` is the number of calls to oracle `o` in `τ`; its
  expectation is the transcript observable `wpT … (fun τ _ _ => queries o τ)`, which
  `wpT_seq` composes.
* **Calls are paid for in time.** Surely, a run makes at most as many calls as its running
  time (`Exec.length_le_time`, `Exec.queries_le_time`), so a time bound bounds the expected
  number of calls (`ProbTriple.expected_length_le`) and the expected number of calls to
  each oracle (`ProbTriple.expected_queries_le`): the `q_H`, `q_A` of a reduction.
-/

open scoped ENNReal

namespace Caliper

variable {ι σ : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

/-! ## Query counts -/

/-- The number of calls to oracle `o` recorded in `τ`. -/
def queries [DecidableEq ι] (o : ι) (τ : Transcript ι w) : ℕ := τ.countP fun q => q.o = o

@[simp] theorem queries_nil [DecidableEq ι] (o : ι) : queries o ([] : Transcript ι w) = 0 :=
  rfl

theorem queries_cons [DecidableEq ι] (o : ι) (q : Query ι w) (τ : Transcript ι w) :
    queries o (q :: τ) = queries o τ + if q.o = o then 1 else 0 := by
  simp [queries, List.countP_cons]

@[simp] theorem queries_append [DecidableEq ι] (o : ι) (τ₁ τ₂ : Transcript ι w) :
    queries o (τ₁ ++ τ₂) = queries o τ₁ + queries o τ₂ := by
  simp [queries]

/-- Calls to one oracle are among all calls. -/
theorem queries_le_length [DecidableEq ι] (o : ι) (τ : Transcript ι w) :
    queries o τ ≤ τ.length :=
  List.countP_le_length

/-- Every call is paid for: a run makes at most `time` calls to any one oracle. -/
theorem Exec.queries_le_time [DecidableEq ι] {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (o : ι) :
    queries o τ ≤ t :=
  (queries_le_length o τ).trans h.length_le_time

/-! ## Linearity over finite sums -/

theorem wpT_zero {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ : σ} :
    wpT S I C c s σ₀ (fun _ _ _ => 0) = 0 :=
  le_antisymm (wpT_const_le 0) zero_le

/-- `wpT` commutes with finite sums. -/
theorem wpT_finset_sum {α : Type} (A : Finset α) {I : Impl ι σ w} {c : Stmt ι w}
    {s : State w} {σ₀ : σ} (f : α → Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ (fun τ r σ' => ∑ a ∈ A, f a τ r σ') =
      ∑ a ∈ A, wpT S I C c s σ₀ (f a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using wpT_zero
  | insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wpT_add, ih]

/-! ## Expected call counts -/

namespace ProbTriple

variable {I : Impl ι σ w}

/-- **Expected call count from a time bound.** Every call costs one time unit, so the
expected number of calls is at most the expected time bound. -/
theorem expected_length_le {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) {s : State w} {σ₀ : σ} (hs : P s σ₀) :
    wpT S I C c s σ₀ (fun τ _ _ => (τ.length : ℝ≥0∞)) ≤ T :=
  (wpT_mono_support fun _ _ _ he _ => by dsimp only; exact_mod_cast he.length_le_time).trans
    (h s σ₀ hs).2

/-- **Expected calls per oracle (G7).** `E[#calls to o] ≤ T`. -/
theorem expected_queries_le [DecidableEq ι] {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I C P c Q T D M) {s : State w} {σ₀ : σ}
    (hs : P s σ₀) (o : ι) :
    wpT S I C c s σ₀ (fun τ _ _ => (queries o τ : ℝ≥0∞)) ≤ T :=
  (wpT_mono fun τ _ _ => by exact_mod_cast queries_le_length o τ).trans
    (h.expected_length_le hs)

end ProbTriple

end Caliper
