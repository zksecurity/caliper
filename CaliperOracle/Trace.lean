import CaliperOracle.Exec
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Oracle implementations and transcript weights

The distributional layer of the oracle prototype (design of record `docs/design/oracles.md` §3).
`Exec` never mentions an oracle: it ranges over every answer. What an oracle *does* is an
implementation, and its only contact with programs is the weight it gives a transcript.

* **Implementations are Lean functions (R1, G10).** `Impl ι σ w` maps a port, the argument
  words and a hidden state `σ` to a distribution over an answer and the next hidden state.
  `σ` is any type (no countability, no measurability). The answer is an `Option`: `none` is
  an *oracle abort* (G8), and its mass is lost exactly like the mass of a fault or of
  divergence. `DImpl` is the executable, deterministic fragment, and `DImpl.toImpl` its
  Dirac embedding.
* **Weights.** `trace I σ₀ τ σ'` is the probability that, started in hidden state `σ₀` and
  asked the questions recorded in `τ`, the implementation gives exactly the recorded
  answers and ends in `σ'`. It threads the hidden state and obeys a chain rule
  (`trace_append`). For a deterministic implementation it is `0` or `1`, decided by
  replaying the transcript (`trace_toImpl`).
* **Kraft.** The transcripts one deterministic strategy can produce form a prefix-free
  tree (`StratSet`; a program's terminating transcripts are one, by `Exec.coherent`).
  Their total likelihood is at most one, for *every* implementation (`kraft`). Aborts only
  make the inequality looser: the `some`-mass of one step is at most one
  (`Impl.tsum_some_le_one`).
* **Ports.** `Impl.comap` restricts an implementation along a port map, `Impl.sum` runs two
  side by side on paired hidden states; `trace_comap` transports weights along a renaming.
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι κ σ ρ : Type} {w : ℕ}

/-! ## Indicators -/

open Classical in
/-- The indicator of a proposition, as an extended nonnegative real. -/
noncomputable def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  classical
  unfold ind; split <;> simp

@[simp] theorem ind_true {p : Prop} (h : p) : ind p = 1 := by
  classical
  simp [ind, h]

@[simp] theorem ind_false {p : Prop} (h : ¬ p) : ind p = 0 := by
  classical
  simp [ind, h]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  classical
  by_cases hp : p
  · rw [ind_true hp, ind_true (h hp)]
  · rw [ind_false hp]; exact zero_le

/-! ## Implementations -/

/-- A stateful randomized oracle implementation (R1): any Lean function from the call (port,
argument words) and the hidden state to a distribution over an answer and the next hidden
state. `none` is an oracle abort (G8): its mass is lost, like a fault. -/
abbrev Impl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → PMF (Option (List (Word w) × σ))

/-- A deterministic implementation: the executable fragment (fixed tapes, a real hash, a
concrete group, a seeded sampler). `none` is an abort. -/
abbrev DImpl (ι σ : Type) (w : ℕ) := ι → List (Word w) → σ → Option (List (Word w) × σ)

/-- A deterministic implementation as a Dirac-valued one. -/
noncomputable def DImpl.toImpl (H : DImpl ι σ w) : Impl ι σ w :=
  fun o x st => PMF.pure (H o x st)

/-- Restrict an implementation of the big interface to the ports in the image of `e`. -/
def Impl.comap (I : Impl κ σ w) (e : ι → κ) : Impl ι σ w := fun o => I (e o)

/-- Restrict a deterministic implementation along `e`. -/
def DImpl.comap (H : DImpl κ σ w) (e : ι → κ) : DImpl ι σ w := fun o => H (e o)

/-- Two implementations side by side on paired hidden states: a call to a left port moves
only the left state, a call to a right port only the right state. -/
noncomputable def Impl.sum (I : Impl ι σ w) (J : Impl κ ρ w) : Impl (ι ⊕ κ) (σ × ρ) w
  | .inl o, x, st => (I o x st.1).map (Option.map fun p => (p.1, (p.2, st.2)))
  | .inr o, x, st => (J o x st.2).map (Option.map fun p => (p.1, (st.1, p.2)))

/-- Two deterministic implementations side by side. -/
def DImpl.sum (H : DImpl ι σ w) (K : DImpl κ ρ w) : DImpl (ι ⊕ κ) (σ × ρ) w
  | .inl o, x, st => (H o x st.1).map fun p => (p.1, (p.2, st.2))
  | .inr o, x, st => (K o x st.2).map fun p => (p.1, (st.1, p.2))

@[simp] theorem Impl.comap_apply (I : Impl κ σ w) (e : ι → κ) (o : ι) :
    I.comap e o = I (e o) := rfl

theorem Impl.comap_id (I : Impl ι σ w) : I.comap id = I := rfl

theorem Impl.comap_comap {μ : Type} (I : Impl μ σ w) (f : κ → μ) (e : ι → κ) :
    (I.comap f).comap e = I.comap (f ∘ e) := rfl

theorem DImpl.toImpl_comap (H : DImpl κ σ w) (e : ι → κ) :
    (H.comap e).toImpl = H.toImpl.comap e := rfl

theorem DImpl.toImpl_sum (H : DImpl ι σ w) (K : DImpl κ ρ w) :
    (H.sum K).toImpl = H.toImpl.sum K.toImpl := by
  funext o x st
  cases o <;> simp [DImpl.toImpl, DImpl.sum, Impl.sum, PMF.pure_map]

/-- The pushforward of a distribution along an injective map, at an image point. -/
theorem pmf_map_apply_of_injective {α β : Type} (p : PMF α) {g : α → β}
    (hg : Function.Injective g) (a : α) : p.map g (g a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    rw [ite_eq_right]
    exact fun h => hb (hg h).symm

/-- The pushforward of a distribution vanishes off the image. -/
theorem pmf_map_apply_of_not_mem_range {α β : Type} (p : PMF α) {g : α → β} {b : β}
    (hb : ∀ a, g a ≠ b) : p.map g b = 0 := by
  classical
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun a => ite_eq_right fun h => hb a h.symm

open Classical in
/-- A left call of a sum: the right state is untouched. -/
theorem Impl.sum_inl_apply (I : Impl ι σ w) (J : Impl κ ρ w) (o : ι) (x : List (Word w))
    (st : σ × ρ) (a : List (Word w)) (st' : σ × ρ) :
    I.sum J (.inl o) x st (some (a, st')) =
      if st'.2 = st.2 then I o x st.1 (some (a, st'.1)) else 0 := by
  have hinj : Function.Injective
      (Option.map (fun p : List (Word w) × σ => (p.1, (p.2, st.2)))) :=
    Option.map_injective fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  simp only [Impl.sum]
  split
  · rename_i h
    have : (some (a, st') : Option (List (Word w) × σ × ρ)) =
        Option.map (fun p : List (Word w) × σ => (p.1, (p.2, st.2))) (some (a, st'.1)) := by
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      exact Prod.ext rfl h
    rw [this, pmf_map_apply_of_injective _ hinj]
  · rename_i h
    refine pmf_map_apply_of_not_mem_range _ fun z hz => ?_
    cases z with
    | none => cases hz
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz
      exact h (hz.2 ▸ rfl)

open Classical in
/-- A right call of a sum: the left state is untouched. -/
theorem Impl.sum_inr_apply (I : Impl ι σ w) (J : Impl κ ρ w) (o : κ) (x : List (Word w))
    (st : σ × ρ) (a : List (Word w)) (st' : σ × ρ) :
    I.sum J (.inr o) x st (some (a, st')) =
      if st'.1 = st.1 then J o x st.2 (some (a, st'.2)) else 0 := by
  have hinj : Function.Injective
      (Option.map (fun p : List (Word w) × ρ => (p.1, (st.1, p.2)))) :=
    Option.map_injective fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.2
  simp only [Impl.sum]
  split
  · rename_i h
    have : (some (a, st') : Option (List (Word w) × σ × ρ)) =
        Option.map (fun p : List (Word w) × ρ => (p.1, (st.1, p.2))) (some (a, st'.2)) := by
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      exact Prod.ext h rfl
    rw [this, pmf_map_apply_of_injective _ hinj]
  · rename_i h
    refine pmf_map_apply_of_not_mem_range _ fun z hz => ?_
    cases z with
    | none => cases hz
    | some p =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz
      exact h (hz.2 ▸ rfl)

/-- One step never puts more than mass one on proper answers: whatever is missing is the
abort mass `I o x st none`. -/
theorem Impl.tsum_some_le_one (I : Impl ι σ w) (o : ι) (x : List (Word w)) (st : σ) :
    ∑' a, ∑' st', I o x st (some (a, st')) ≤ 1 := by
  rw [← tsum_prod (f := fun a st' => I o x st (some (a, st')))]
  calc ∑' p : List (Word w) × σ, I o x st (some (p.1, p.2))
      = ∑' p : List (Word w) × σ, I o x st (some p) := rfl
    _ ≤ ∑' z, I o x st z := tsum_comp_le_tsum_of_injective (Option.some_injective _) _
    _ = 1 := PMF.tsum_coe _

/-- **Lossless and well-shaped.** On every well-formed call, the implementation answers
(no abort) with an answer of the interface's length, almost surely. -/
def Impl.Lossless (S : OSpec ι) (I : Impl ι σ w) : Prop :=
  ∀ o x st, x.length = S.dom o →
    ∑' a, ∑' st', I o x st (some (a, st')) * ind (a.length = S.cod o) = 1

theorem Impl.Lossless.comap {S : OSpec κ} {I : Impl κ σ w} (h : I.Lossless S) (e : ι → κ) :
    (I.comap e).Lossless (S.comap e) :=
  fun o x st hx => h (e o) x st hx

/-- A deterministic implementation is lossless when it answers every well-formed call with
an answer of the right length. -/
theorem DImpl.toImpl_lossless {S : OSpec ι} {H : DImpl ι σ w}
    (h : ∀ o x st, x.length = S.dom o →
      ∃ a st', H o x st = some (a, st') ∧ a.length = S.cod o) :
    H.toImpl.Lossless S := by
  classical
  intro o x st hx
  obtain ⟨a₀, st₀, hH, hl⟩ := h o x st hx
  rw [← tsum_prod (f := fun a st' => H.toImpl o x st (some (a, st')) *
    ind (a.length = S.cod o))]
  rw [tsum_eq_single (a₀, st₀)]
  · simp [DImpl.toImpl, hH, hl]
  · intro p hp
    simp only [DImpl.toImpl, hH, PMF.pure_apply, Option.some.injEq]
    rw [ite_eq_right (fun h => hp (Prod.ext_iff.mpr (Prod.mk.inj h))), zero_mul]

/-- Lossless implementations stay lossless side by side. -/
theorem Impl.Lossless.sum {S₁ : OSpec ι} {S₂ : OSpec κ} {I : Impl ι σ w} {J : Impl κ ρ w}
    (h₁ : I.Lossless S₁) (h₂ : J.Lossless S₂) : (I.sum J).Lossless (S₁.sum S₂) := by
  classical
  rintro (o | o) x ⟨a₀, b₀⟩ hx
  · rw [← h₁ o x a₀ hx]
    congr 1; funext a
    rw [tsum_prod' (f := fun st' => I.sum J (.inl o) x (a₀, b₀) (some (a, st')) *
      ind (a.length = (S₁.sum S₂).cod (.inl o)))]
    congr 1; funext a'
    simp only [Impl.sum_inl_apply, ite_mul, zero_mul, OSpec.sum_cod_inl]
    rw [tsum_ite_eq]
  · rw [← h₂ o x b₀ hx]
    congr 1; funext a
    rw [tsum_prod' (f := fun st' => I.sum J (.inr o) x (a₀, b₀) (some (a, st')) *
      ind (a.length = (S₁.sum S₂).cod (.inr o)))]
    rw [tsum_comm]
    congr 1; funext b'
    simp only [Impl.sum_inr_apply, ite_mul, zero_mul, OSpec.sum_cod_inr]
    rw [tsum_ite_eq]

/-! ## Transcript weights -/

open Classical in
/-- `trace I σ₀ τ σ'`: the probability that, started in hidden state `σ₀` and asked the
questions recorded in `τ`, the implementation gives exactly the recorded answers (never
aborting) and ends in hidden state `σ'`. -/
noncomputable def trace (I : Impl ι σ w) : σ → Transcript ι w → σ → ℝ≥0∞
  | σ₀, [], σ' => if σ' = σ₀ then 1 else 0
  | σ₀, q :: τ, σ' => ∑' σ₁, I q.o q.arg σ₀ (some (q.ans, σ₁)) * trace I σ₁ τ σ'

open Classical in
@[simp] theorem trace_nil (I : Impl ι σ w) (σ₀ σ' : σ) :
    trace I σ₀ [] σ' = if σ' = σ₀ then 1 else 0 := by
  simp only [trace]

@[simp] theorem trace_cons (I : Impl ι σ w) (σ₀ σ' : σ) (q : Query ι w)
    (τ : Transcript ι w) :
    trace I σ₀ (q :: τ) σ' = ∑' σ₁, I q.o q.arg σ₀ (some (q.ans, σ₁)) * trace I σ₁ τ σ' :=
  rfl

theorem trace_nil_self (I : Impl ι σ w) (σ₀ : σ) : trace I σ₀ [] σ₀ = 1 := by
  simp

/-- A single interaction weighs what the implementation gives the recorded answer. -/
theorem trace_singleton (I : Impl ι σ w) (σ₀ σ' : σ) (q : Query ι w) :
    trace I σ₀ [q] σ' = I q.o q.arg σ₀ (some (q.ans, σ')) := by
  classical
  simp only [trace_cons, trace_nil, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single σ']
  · simp
  · intro b hb
    rw [ite_eq_right (Ne.symm hb)]

/-- **Chain rule** for transcript weights: the hidden state is the only channel between
the two halves of a transcript. -/
theorem trace_append (I : Impl ι σ w) (σ₀ σ₂ : σ) (τ₁ τ₂ : Transcript ι w) :
    trace I σ₀ (τ₁ ++ τ₂) σ₂ = ∑' σ₁, trace I σ₀ τ₁ σ₁ * trace I σ₁ τ₂ σ₂ := by
  classical
  induction τ₁ generalizing σ₀ with
  | nil =>
    simp only [List.nil_append, trace_nil, ite_mul, one_mul, zero_mul]
    rw [tsum_ite_eq]
  | cons q τ ih =>
    simp only [List.cons_append, trace_cons, ih, ENNReal.tsum_mul_left.symm,
      ENNReal.tsum_mul_right.symm]
    rw [tsum_comm]
    congr 1; funext σ₁; congr 1; funext σ₁'; ring

/-- Weights transport along a port renaming. -/
theorem trace_comap (I : Impl κ σ w) (e : ι → κ) (σ₀ σ' : σ) (τ : Transcript ι w) :
    trace (I.comap e) σ₀ τ σ' = trace I σ₀ (τ.map (Query.map e)) σ' := by
  induction τ generalizing σ₀ with
  | nil => rfl
  | cons q τ ih => simp only [trace_cons, List.map_cons, ih]; rfl

/-! ### Deterministic implementations: weights are `0` or `1` -/

/-- Replay a transcript against a deterministic implementation: the final hidden state if
every recorded answer is the one the implementation gives, `none` otherwise. -/
def DImpl.replay (H : DImpl ι σ w) : σ → Transcript ι w → Option σ
  | st, [] => some st
  | st, q :: τ =>
    match H q.o q.arg st with
    | some (a, st₁) => if a = q.ans then H.replay st₁ τ else none
    | none => none

@[simp] theorem DImpl.replay_nil (H : DImpl ι σ w) (st : σ) : H.replay st [] = some st := rfl

theorem DImpl.replay_cons (H : DImpl ι σ w) (st : σ) (q : Query ι w) (τ : Transcript ι w) :
    H.replay st (q :: τ) =
      match H q.o q.arg st with
      | some (a, st₁) => if a = q.ans then H.replay st₁ τ else none
      | none => none := rfl

/-- Replaying a concatenation replays the halves in turn. -/
theorem DImpl.replay_append (H : DImpl ι σ w) (st : σ) (τ₁ τ₂ : Transcript ι w) :
    H.replay st (τ₁ ++ τ₂) = (H.replay st τ₁).bind fun st₁ => H.replay st₁ τ₂ := by
  induction τ₁ generalizing st with
  | nil => rfl
  | cons q τ ih =>
    simp only [List.cons_append, DImpl.replay_cons]
    rcases H q.o q.arg st with _ | ⟨a, st₁⟩
    · rfl
    · dsimp only
      split
      · exact ih st₁
      · rfl

open Classical in
/-- **The weight of a transcript under a deterministic implementation** is `1` if replaying
it ends in `st'`, and `0` otherwise. -/
theorem trace_toImpl (H : DImpl ι σ w) (st st' : σ) (τ : Transcript ι w) :
    trace H.toImpl st τ st' = if H.replay st τ = some st' then 1 else 0 := by
  induction τ generalizing st with
  | nil =>
    simp only [trace_nil, DImpl.replay_nil, Option.some.injEq]
    by_cases h : st' = st
    · simp [h]
    · simp [h, Ne.symm h]
  | cons q τ ih =>
    rw [trace_cons, DImpl.replay_cons]
    simp only [DImpl.toImpl, PMF.pure_apply, ih]
    rcases hH : H q.o q.arg st with _ | ⟨a, st₁⟩
    · simp
    · dsimp only
      by_cases ha : a = q.ans
      · subst ha
        simp only [Option.some.injEq, Prod.mk.injEq, true_and, ite_true, ite_mul, one_mul,
          zero_mul]
        rw [tsum_ite_eq]
      · simp only [Option.some.injEq, Prod.mk.injEq, ite_eq_right ha, ite_mul, one_mul, zero_mul]
        refine tsum_eq_zero_iff.mpr fun σ₁ => ?_
        rw [ite_eq_right (fun h => ha h.1.symm)]

/-- Deterministic weights are `0` or `1`. -/
theorem trace_toImpl_eq_zero_or_one (H : DImpl ι σ w) (st st' : σ) (τ : Transcript ι w) :
    trace H.toImpl st τ st' = 0 ∨ trace H.toImpl st τ st' = 1 := by
  classical
  rw [trace_toImpl]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem trace_toImpl_eq_one_iff (H : DImpl ι σ w) (st st' : σ) (τ : Transcript ι w) :
    trace H.toImpl st τ st' = 1 ↔ H.replay st τ = some st' := by
  classical
  rw [trace_toImpl]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false zero_ne_one ‹_›

/-! ## The Kraft inequality for oracle strategies -/

/-- Likelihood of a transcript, marginalizing the final hidden state. -/
noncomputable def lik (I : Impl ι σ w) (σ₀ : σ) (τ : Transcript ι w) : ℝ≥0∞ :=
  ∑' σ', trace I σ₀ τ σ'

theorem lik_nil (I : Impl ι σ w) (σ₀ : σ) : lik I σ₀ [] = 1 := by
  classical
  simp only [lik, trace_nil]
  rw [tsum_ite_eq]

theorem lik_cons (I : Impl ι σ w) (σ₀ : σ) (q : Query ι w) (τ : Transcript ι w) :
    lik I σ₀ (q :: τ) = ∑' σ₁, I q.o q.arg σ₀ (some (q.ans, σ₁)) * lik I σ₁ τ := by
  simp only [lik, trace_cons]
  rw [tsum_comm]
  congr 1; funext σ₁
  rw [ENNReal.tsum_mul_left]

/-- A set of transcripts that a single deterministic strategy could produce: after any
common prefix, two members have both stopped or both ask the same next question. The
terminating transcripts of a program from a fixed state form one (`Exec.coherent`). -/
def StratSet (T : Set (Transcript ι w)) : Prop := ∀ τ₁ ∈ T, ∀ τ₂ ∈ T, Coh τ₁ () τ₂ ()

theorem StratSet.mono {T T' : Set (Transcript ι w)} (h : StratSet T') (hT : T ⊆ T') :
    StratSet T :=
  fun τ₁ h₁ τ₂ h₂ => h τ₁ (hT h₁) τ₂ (hT h₂)

theorem kraft_nil_mem (I : Impl ι σ w) {T : Set (Transcript ι w)} (hT : StratSet T)
    (h : [] ∈ T) (σ₀ : σ) : ∑' τ, T.indicator (lik I σ₀) τ ≤ 1 := by
  classical
  have hsub : T ⊆ {[]} := by
    intro τ hτ
    rcases hT [] h τ hτ [] [] τ rfl rfl with ⟨-, h2, -⟩ | ⟨_, _, _, _, h1, -⟩
    · exact h2
    · cases h1
  calc ∑' τ, T.indicator (lik I σ₀) τ
      ≤ ∑' τ, ({[]} : Set (Transcript ι w)).indicator (lik I σ₀) τ :=
        tsum_le_tsum fun τ => Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le) τ
    _ = 1 := by
        simp only [Set.indicator_apply, Set.mem_singleton_iff]
        rw [tsum_ite_eq, lik_nil]

/-- **Kraft, length-bounded.** Over a strategy set of transcripts of length at most `N`,
the likelihoods sum to at most one. The inductive step splits on the first answer; its
weights are the `some`-mass of one step, at most one (aborts are lost mass). -/
theorem kraft_bounded (I : Impl ι σ w) :
    ∀ N (T : Set (Transcript ι w)), (∀ τ ∈ T, τ.length ≤ N) → StratSet T →
      ∀ σ₀, ∑' τ, T.indicator (lik I σ₀) τ ≤ 1 := by
  classical
  intro N
  induction N with
  | zero =>
    intro T hlen hT σ₀
    by_cases h : [] ∈ T
    · exact kraft_nil_mem I hT h σ₀
    · have : ∀ τ, T.indicator (lik I σ₀) τ = 0 := by
        intro τ
        apply Set.indicator_of_notMem
        intro hτ
        have := hlen τ hτ
        rw [Nat.le_zero, List.length_eq_zero_iff] at this
        exact h (this ▸ hτ)
      simp [this]
  | succ N ih =>
    intro T hlen hT σ₀
    by_cases h : [] ∈ T
    · exact kraft_nil_mem I hT h σ₀
    by_cases hne : T.Nonempty
    swap
    · have : ∀ τ, T.indicator (lik I σ₀) τ = 0 := fun τ =>
        Set.indicator_of_notMem (fun hτ => hne ⟨τ, hτ⟩) _
      simp [this]
    obtain ⟨τ₀, h₀⟩ := hne
    cases τ₀ with
    | nil => exact absurd h₀ h
    | cons q₀ ρ₀ =>
      -- every transcript in `T` opens with the same question `(q₀.o, q₀.arg)`
      have hform : ∀ τ ∈ T, ∃ a ρ, τ = (⟨q₀.o, q₀.arg, a⟩ : Query ι w) :: ρ := by
        intro τ hτ
        cases τ with
        | nil => exact absurd hτ h
        | cons q ρ =>
          rcases hT _ h₀ _ hτ [] _ _ rfl rfl with ⟨h1, -⟩ | ⟨q₁, q₂, _, _, e₁, e₂, ho, ha⟩
          · cases h1
          · simp only [List.cons.injEq] at e₁ e₂
            obtain ⟨rfl, -⟩ := e₁
            obtain ⟨rfl, rfl⟩ := e₂
            exact ⟨q.ans, ρ, by rw [ho, ha]⟩
      let g : List (Word w) × Transcript ι w → Transcript ι w :=
        fun p => ⟨q₀.o, q₀.arg, p.1⟩ :: p.2
      have hg : Function.Injective g := by
        rintro ⟨a, ρ⟩ ⟨a', ρ'⟩ e
        simp only [g, List.cons.injEq, Query.mk.injEq, true_and] at e
        rw [e.1, e.2]
      let Ta : List (Word w) → Set (Transcript ι w) := fun a => {ρ | g (a, ρ) ∈ T}
      have hsplit : ∀ a ρ, T.indicator (lik I σ₀) (g (a, ρ)) =
          ∑' σ₁, I q₀.o q₀.arg σ₀ (some (a, σ₁)) * (Ta a).indicator (lik I σ₁) ρ := by
        intro a ρ
        by_cases hm : g (a, ρ) ∈ T
        · rw [Set.indicator_of_mem hm]
          simp only [Set.indicator_of_mem (show ρ ∈ Ta a from hm)]
          exact lik_cons I σ₀ _ ρ
        · rw [Set.indicator_of_notMem hm]
          simp [Set.indicator_of_notMem (show ρ ∉ Ta a from hm)]
      have hIH : ∀ a σ₁, ∑' ρ, (Ta a).indicator (lik I σ₁) ρ ≤ 1 := by
        intro a σ₁
        refine ih (Ta a) (fun ρ hρ => ?_) (fun ρ₁ h₁ ρ₂ h₂ => Coh_cons (hT _ h₁ _ h₂)) σ₁
        have := hlen _ hρ
        simp only [g, List.length_cons] at this
        omega
      rw [← hg.tsum_eq]
      · rw [tsum_prod (f := fun a ρ => T.indicator (lik I σ₀) (g (a, ρ)))]
        simp_rw [hsplit]
        calc ∑' a, ∑' ρ, ∑' σ₁, I q₀.o q₀.arg σ₀ (some (a, σ₁)) * (Ta a).indicator (lik I σ₁) ρ
            = ∑' a, ∑' σ₁, I q₀.o q₀.arg σ₀ (some (a, σ₁)) *
                ∑' ρ, (Ta a).indicator (lik I σ₁) ρ := by
              congr 1; funext a
              rw [tsum_comm]
              congr 1; funext σ₁
              rw [ENNReal.tsum_mul_left]
          _ ≤ ∑' a, ∑' σ₁, I q₀.o q₀.arg σ₀ (some (a, σ₁)) * 1 :=
              tsum_le_tsum fun a => tsum_le_tsum fun σ₁ => by
                gcongr; exact hIH a σ₁
          _ ≤ 1 := by simp only [mul_one]; exact I.tsum_some_le_one _ _ _
      · intro τ hτ
        have hm : τ ∈ T := by
          by_contra hc; exact hτ (Set.indicator_of_notMem hc _)
        obtain ⟨a, ρ, rfl⟩ := hform τ hm
        exact ⟨(a, ρ), rfl⟩

/-- **Kraft inequality for oracle strategies.** Summing a stateful randomized
implementation's transcript likelihoods over the transcripts of one deterministic strategy
gives at most one. The transcript analogue of "the uniform tape is a probability measure",
for *every* implementation; abort mass only lowers the sum. Proved from `kraft_bounded` by
truncating at the longest transcript of each finite partial sum. -/
theorem kraft (I : Impl ι σ w) {T : Set (Transcript ι w)} (hT : StratSet T) (σ₀ : σ) :
    ∑' τ, T.indicator (lik I σ₀) τ ≤ 1 := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  let N := F.sup List.length
  let TN : Set (Transcript ι w) := T ∩ {τ | τ.length ≤ N}
  calc ∑ τ ∈ F, T.indicator (lik I σ₀) τ = ∑ τ ∈ F, TN.indicator (lik I σ₀) τ := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        have hl : τ.length ≤ N := Finset.le_sup (f := List.length) hτ
        by_cases hm : τ ∈ T
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (show τ ∈ TN from ⟨hm, hl⟩)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun (h : τ ∈ TN) => hm h.1)]
    _ ≤ ∑' τ, TN.indicator (lik I σ₀) τ := sum_le_tsum F
    _ ≤ 1 := kraft_bounded I N TN (fun τ (h : τ ∈ TN) => h.2)
        (hT.mono Set.inter_subset_left) σ₀

end Caliper.Oracle
