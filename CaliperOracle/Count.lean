import CaliperOracle.Logic

/-!
# Counting calls, oracle traffic and oracle-held memory

Step 14 of the prototype plan (design of record `docs/design/oracles.md` §7, G7 and G13): what
a run's transcript says about the cost of its oracle use, beyond the running time.

* **Query counts (G7).** `queries o τ` is the number of calls to port `o` in `τ`; its
  expectation is the transcript observable `wpT … (fun τ _ _ => queries o τ)`, which
  `wpT_seq` composes. Every call is paid for in the running time
  (`Exec.queries_mul_price_le_time`), so a time bound bounds the expected call count
  (`ProbTriple.expected_queries_le`): the `q_H`, `q_A` of a reduction.
* **Oracle traffic (G1).** Under an interface-honest table (`OCost.HonestFor S k`, part of
  `OCost.AdmissibleFor`) the expected number of words moved through the oracle interface
  is at most `k · T` (`ProbTriple.expected_words_le`), from the sure bound
  `Exec.words_le_time`.
* **Oracle-held memory (G13).** `D` and `M` count machine buffers only; words an
  implementation keeps in its hidden state are not in them. `Impl.SizeBounded size growth`
  says each call to port `o` grows the hidden state by at most `growth o` (in a size
  measure the user chooses). Then along every transcript of positive weight the size grows
  by at most the transcript's growth (`trace_size_le`), the expected final size is at most
  the initial size plus the expected growth (`wpT_size_le`, and per port through the
  expected call counts, `wpT_size_le_queries`), and a time bound bounds it when growth is
  priced (`ProbTriple.expected_size_le`). Growth-0 ports keep any size bound
  (`ProbTriple.size_le_of_growth_zero`): the condition for a "pure-Caliper" space claim.

A combined memory judgment (machine plus oracle footprint, design §13 question 2) is not
attempted here.
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι σ : Type} {w : ℕ} {S : OSpec ι} {C : OCost ι}

/-! ## Query counts -/

/-- The number of calls to port `o` recorded in `τ`. -/
def queries [DecidableEq ι] (o : ι) (τ : Transcript ι w) : ℕ := τ.countP fun q => q.o = o

@[simp] theorem queries_nil [DecidableEq ι] (o : ι) : queries o ([] : Transcript ι w) = 0 :=
  rfl

theorem queries_cons [DecidableEq ι] (o : ι) (q : Query ι w) (τ : Transcript ι w) :
    queries o (q :: τ) = queries o τ + if q.o = o then 1 else 0 := by
  simp [queries, List.countP_cons]

@[simp] theorem queries_append [DecidableEq ι] (o : ι) (τ₁ τ₂ : Transcript ι w) :
    queries o (τ₁ ++ τ₂) = queries o τ₁ + queries o τ₂ := by
  simp [queries]

/-- Calls to one port are part of the transcript's price. -/
theorem queries_mul_price_le_price [DecidableEq ι] (C : OCost ι) (o : ι)
    (τ : Transcript ι w) : queries o τ * C.query o ≤ τ.price C := by
  induction τ with
  | nil => simp
  | cons q τ ih =>
    rw [queries_cons]
    simp only [Transcript.price, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs with h
    · subst h; rw [Nat.add_mul, one_mul]; omega
    · rw [add_zero]; omega

/-- Every call is paid for: `queries o τ · C.query o ≤ time`. -/
theorem Exec.queries_mul_price_le_time [DecidableEq ι] {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (o : ι) :
    queries o τ * C.query o ≤ t :=
  (queries_mul_price_le_price C o τ).trans h.price_le_time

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

/-! ## Expected cost of oracle use -/

namespace ProbTriple

variable {I : Impl ι σ w}

/-- The expected total price of the calls is part of the expected time. -/
theorem expected_price_le {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) {s : State w} {σ₀ : σ} (hs : P s σ₀) :
    wpT S I C c s σ₀ (fun τ _ _ => (τ.price C : ℝ≥0∞)) ≤ T :=
  (wpT_mono_support fun _ _ _ he _ => by dsimp only; exact_mod_cast he.price_le_time).trans
    (h s σ₀ hs).2

/-- **Expected call counts from a time bound (G7).** `C.query o · E[#calls to o] ≤ T`. -/
theorem expected_queries_le [DecidableEq ι] {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I C P c Q T D M) {s : State w} {σ₀ : σ}
    (hs : P s σ₀) (o : ι) :
    (C.query o : ℝ≥0∞) * wpT S I C c s σ₀ (fun τ _ _ => (queries o τ : ℝ≥0∞)) ≤ T := by
  rw [← wpT_const_mul]
  refine le_trans (wpT_mono fun τ _ _ => ?_) (h.expected_price_le hs)
  rw [mul_comm]
  exact_mod_cast queries_mul_price_le_price C o τ

/-- **Oracle traffic is paid for (G1).** Under a table honest for the interface at rate
`k`, the expected number of words a run moves through the oracle interface is at most
`k · T`. -/
theorem expected_words_le {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    {k : ℕ} (h : ProbTriple S I C P c Q T D M) (hH : C.HonestFor S k) {s : State w}
    {σ₀ : σ} (hs : P s σ₀) :
    wpT S I C c s σ₀ (fun τ _ _ => (τ.words : ℝ≥0∞)) ≤ k * T := by
  calc wpT S I C c s σ₀ (fun τ _ _ => (τ.words : ℝ≥0∞))
      ≤ wpT S I C c s σ₀ (fun _ r _ => (k : ℝ≥0∞) * r.2.1) :=
        wpT_mono_support fun _ _ _ he _ => by exact_mod_cast he.words_le_time hH
    _ = k * wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) := wpT_const_mul _ _
    _ ≤ k * T := by gcongr; exact (h s σ₀ hs).2

end ProbTriple

/-! ## Oracle-held memory -/

/-- **Bounded growth of the hidden state (G13).** Each call to port `o` with positive
probability grows `size` of the hidden state by at most `growth o`. `size` is the user's
measure of the oracle's memory (table entries, stored words, snapshots). -/
structure Impl.SizeBounded (I : Impl ι σ w) (size : σ → ℕ) (growth : ι → ℕ) : Prop where
  step : ∀ o x st a st', I o x st (some (a, st')) ≠ 0 → size st' ≤ size st + growth o

/-- The growth a transcript's calls are allowed. -/
def Transcript.growth (g : ι → ℕ) (τ : Transcript ι w) : ℕ := (τ.map fun q => g q.o).sum

@[simp] theorem Transcript.growth_nil (g : ι → ℕ) :
    Transcript.growth g ([] : Transcript ι w) = 0 := rfl

@[simp] theorem Transcript.growth_cons (g : ι → ℕ) (q : Query ι w) (τ : Transcript ι w) :
    Transcript.growth g (q :: τ) = g q.o + τ.growth g := by
  simp [Transcript.growth]

/-- Growth summed per port: `∑ₒ growth o · queries o τ`. -/
theorem Transcript.growth_eq_sum_queries [Fintype ι] [DecidableEq ι] (g : ι → ℕ)
    (τ : Transcript ι w) : τ.growth g = ∑ o, g o * queries o τ := by
  induction τ with
  | nil => simp
  | cons q τ ih =>
    simp only [Transcript.growth_cons, queries_cons, Nat.mul_add, Finset.sum_add_distrib, ih,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    omega

/-- Priced growth: if each port's growth is at most `k` times its price, a transcript's
growth is at most `k` times its price. -/
theorem Transcript.growth_le_price {g : ι → ℕ} {k : ℕ} (C : OCost ι)
    (hg : ∀ o, g o ≤ k * C.query o) (τ : Transcript ι w) : τ.growth g ≤ k * τ.price C := by
  induction τ with
  | nil => simp
  | cons q τ ih =>
    simp only [Transcript.growth_cons, Transcript.price, List.map_cons, List.sum_cons,
      Nat.mul_add] at ih ⊢
    exact Nat.add_le_add (hg q.o) ih

/-- **Footprint along a transcript.** On every transcript the implementation produces with
positive weight, the hidden state grows by at most the transcript's growth. -/
theorem trace_size_le {I : Impl ι σ w} {size : σ → ℕ} {g : ι → ℕ} (h : I.SizeBounded size g)
    {σ₀ σ' : σ} {τ : Transcript ι w} (ht : trace I σ₀ τ σ' ≠ 0) :
    size σ' ≤ size σ₀ + τ.growth g := by
  classical
  induction τ generalizing σ₀ with
  | nil =>
    simp only [trace_nil, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ht
    subst ht; simp
  | cons q τ ih =>
    rw [trace_cons] at ht
    obtain ⟨σ₁, h₁⟩ : ∃ σ₁, I q.o q.arg σ₀ (some (q.ans, σ₁)) * trace I σ₁ τ σ' ≠ 0 := by
      by_contra hc
      exact ht (tsum_eq_zero_iff.mpr fun σ₁ => not_not.mp fun h => hc ⟨σ₁, h⟩)
    obtain ⟨hI, hτ⟩ := mul_ne_zero_iff.mp h₁
    have := h.step _ _ _ _ _ hI
    have := ih hτ
    simp only [Transcript.growth_cons]
    omega

variable {I : Impl ι σ w}

/-- **Expected footprint.** The expected final size of the hidden state, over terminating
runs, is at most the initial size plus the expected growth of the transcript. -/
theorem wpT_size_le {size : σ → ℕ} {g : ι → ℕ} (hI : I.SizeBounded size g) {c : Stmt ι w}
    {s : State w} {σ₀ : σ} :
    wpT S I C c s σ₀ (fun _ _ σ' => (size σ' : ℝ≥0∞)) ≤
      size σ₀ + wpT S I C c s σ₀ (fun τ _ _ => (τ.growth g : ℝ≥0∞)) := by
  calc wpT S I C c s σ₀ (fun _ _ σ' => (size σ' : ℝ≥0∞))
      ≤ wpT S I C c s σ₀ (fun τ _ _ => (size σ₀ : ℝ≥0∞) + τ.growth g) :=
        wpT_mono_support fun _ _ _ _ ht => by exact_mod_cast trace_size_le hI ht
    _ = _ := by rw [wpT_add]
    _ ≤ _ := by gcongr; exact wpT_const_le _

/-- The expected footprint per port: initial size plus `∑ₒ growth o · E[#calls to o]`. -/
theorem wpT_size_le_queries [Fintype ι] [DecidableEq ι] {size : σ → ℕ} {g : ι → ℕ}
    (hI : I.SizeBounded size g) {c : Stmt ι w} {s : State w} {σ₀ : σ} :
    wpT S I C c s σ₀ (fun _ _ σ' => (size σ' : ℝ≥0∞)) ≤
      size σ₀ + ∑ o, (g o : ℝ≥0∞) * wpT S I C c s σ₀ (fun τ _ _ => (queries o τ : ℝ≥0∞)) := by
  refine (wpT_size_le hI).trans (le_of_eq ?_)
  congr 1
  simp_rw [← wpT_const_mul]
  rw [← wpT_finset_sum]
  congr 1; funext τ _ _
  rw [Transcript.growth_eq_sum_queries]
  push_cast
  rfl

namespace ProbTriple

/-- **Priced oracle memory.** If each call's growth is paid for at rate `k`
(`growth o ≤ k · C.query o`), the expected final size of the hidden state is at most the
initial size plus `k · T`. -/
theorem expected_size_le {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) {size : σ → ℕ} {g : ι → ℕ} {k : ℕ}
    (hI : I.SizeBounded size g) (hg : ∀ o, g o ≤ k * C.query o) {s : State w} {σ₀ : σ}
    (hs : P s σ₀) :
    wp S I C c s σ₀ (fun _ σ' => (size σ' : ℝ≥0∞)) ≤ size σ₀ + k * T := by
  refine (wpT_size_le hI).trans ?_
  gcongr
  calc wpT S I C c s σ₀ (fun τ _ _ => (τ.growth g : ℝ≥0∞))
      ≤ wpT S I C c s σ₀ (fun τ _ _ => (k : ℝ≥0∞) * (τ.price C : ℝ≥0∞)) :=
        wpT_mono fun τ _ _ => by exact_mod_cast Transcript.growth_le_price C hg τ
    _ = k * wpT S I C c s σ₀ (fun τ _ _ => (τ.price C : ℝ≥0∞)) := wpT_const_mul _ _
    _ ≤ k * T := by gcongr; exact h.expected_price_le hs

/-- **Growth-0 ports keep oracle memory bounded.** If no call grows the hidden state, any
size bound on the initial hidden state holds almost surely at the end. -/
theorem size_le_of_growth_zero {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞}
    {D M : ℤ} (h : ProbTriple S I C P c Q T D M) {size : σ → ℕ}
    (hI : I.SizeBounded size fun _ => 0) (n : ℕ) :
    ProbTriple S I C (fun s st => P s st ∧ size st ≤ n) c
      (fun s st => Q s st ∧ size st ≤ n) T D M := by
  rintro s σ₀ ⟨hp, hn⟩
  obtain ⟨h1, h2⟩ := h s σ₀ hp
  refine ⟨le_antisymm (wp_le_one fun _ _ => ind_le_one _) ?_, h2⟩
  rw [← h1]
  refine wpT_mono_support fun τ r σ' _ ht => ind_mono ?_
  rintro ⟨hq, hd, hm⟩
  have := trace_size_le hI ht
  have h0 : τ.growth (fun _ => 0) = 0 := by
    simp [Transcript.growth]
  exact ⟨⟨hq, by omega⟩, hd, hm⟩

end ProbTriple

end Caliper.Oracle
