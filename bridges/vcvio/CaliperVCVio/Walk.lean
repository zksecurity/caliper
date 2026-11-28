import CaliperVCVio.Denote

/-!
# Walking a denotation along a transcript

The combinatorial heart of adequacy. A free-monad tree over `S.toSpec w` is walked along a
Caliper transcript by simulating it with the *replay handler* `replayH`, which answers each
question with the next recorded answer if the recorded call matches the question, and fails
otherwise. Walking the denotation of a program is running Caliper's own interpreter `run`
against the deterministic replay implementation `replayD`, filtered by the clock
(`walk_denote_iff`). Soundness, completeness and monotonicity of the walk then come from
`run_sound`, `run_complete` and `run_mono`.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ : Type} {w : ℕ}

open Classical in
/-- **The replay handler**: answer the next question from the transcript, if the recorded
call is that question and its answer has the port's length. -/
noncomputable def replayH (S : OSpec ι) :
    QueryImpl (S.toSpec w) (StateT (Transcript ι w) Option) :=
  fun q => (fun τ => match τ with
    | [] => none
    | r :: ρ =>
      if h : r.o = q.1 ∧ r.arg = q.2.toList ∧ r.ans.length = S.cod q.1
      then some (⟨r.ans, h.2.2⟩, ρ) else none :
    Transcript ι w → Option (Vec w (S.cod q.1) × Transcript ι w))

/-- Walk a tree along a transcript: the leaf reached and the unconsumed rest. -/
noncomputable def walk (S : OSpec ι) {β : Type} (t : OracleComp (S.toSpec w) β)
    (τ : Transcript ι w) : Option (β × Transcript ι w) :=
  (simulateQ (replayH S) t).run τ

/-- Walk a `Den` computation. -/
noncomputable abbrev walkO (S : OSpec ι) {α : Type} (mx : Den S w α) (τ : Transcript ι w) :
    Option (Option α × Transcript ι w) :=
  walk S mx.run τ

section walk
variable {S : OSpec ι}

@[simp] theorem walk_pure {β : Type} (x : β) (τ : Transcript ι w) :
    walk S (pure x : OracleComp (S.toSpec w) β) τ = some (x, τ) := rfl

theorem walk_bind {β γ : Type} (t : OracleComp (S.toSpec w) β)
    (k : β → OracleComp (S.toSpec w) γ) (τ : Transcript ι w) :
    walk S (t >>= k) τ = (walk S t τ).bind fun p => walk S (k p.1) p.2 := by
  unfold walk
  rw [simulateQ_bind]
  rfl

open Classical in
theorem walk_query_bind {β : Type} (q : S.Q w)
    (k : (S.toSpec w).Range q → OracleComp (S.toSpec w) β) (τ : Transcript ι w) :
    walk S (liftM ((S.toSpec w).query q) >>= k) τ =
      match τ with
      | [] => none
      | r :: ρ =>
        if h : r.o = q.1 ∧ r.arg = q.2.toList ∧ r.ans.length = S.cod q.1
        then walk S (k (⟨r.ans, h.2.2⟩ : Vec w (S.cod q.1))) ρ else none := by
  rw [walk_bind]
  unfold walk
  rw [simulateQ_spec_query]
  rcases τ with _ | ⟨r, ρ⟩
  · rfl
  · show (replayH S q (r :: ρ)).bind _ = _
    simp only [replayH]
    split <;> rfl

@[simp] theorem walkO_pure {α : Type} (x : α) (τ : Transcript ι w) :
    walkO S (pure x : Den S w α) τ = some (some x, τ) := rfl

@[simp] theorem walkO_stop {α : Type} (τ : Transcript ι w) :
    walkO S (stop S : Den S w α) τ = some (none, τ) := rfl

@[simp] theorem walkO_tick (B cost : ℕ) (s' : State w) (d p : ℤ) (τ : Transcript ι w) :
    walkO S (tick S B cost s' d p) τ =
      some (if cost ≤ B then some ([], s', cost, d, p) else none, τ) := rfl

theorem walkO_bind {α β : Type} (mx : Den S w α) (f : α → Den S w β) (τ : Transcript ι w) :
    walkO S (mx >>= f) τ = (walkO S mx τ).bind fun p =>
      match p.1 with
      | none => some (none, p.2)
      | some a => walkO S (f a) p.2 := by
  simp only [walkO, OptionT.run_bind, Option.elimM]
  rw [walk_bind]
  congr 1
  funext p
  rcases p with ⟨_ | a, ρ⟩ <;> rfl

theorem walkO_bind_eq_some {α β : Type} (mx : Den S w α) (f : α → Den S w β)
    (τ ρ : Transcript ι w) (y : β) :
    walkO S (mx >>= f) τ = some (some y, ρ) ↔
      ∃ a ρ₁, walkO S mx τ = some (some a, ρ₁) ∧ walkO S (f a) ρ₁ = some (some y, ρ) := by
  rw [walkO_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨_ | a, ρ₁⟩, h₁, h₂⟩
    · simp at h₂
    · exact ⟨a, ρ₁, h₁, h₂⟩
  · rintro ⟨a, ρ₁, h₁, h₂⟩
    exact ⟨(some a, ρ₁), h₁, h₂⟩

open Classical in
theorem walkO_ask (q : S.Q w) (τ : Transcript ι w) :
    walkO S (ask S q) τ =
      match τ with
      | [] => none
      | r :: ρ =>
        if h : r.o = q.1 ∧ r.arg = q.2.toList ∧ r.ans.length = S.cod q.1
        then some (some ⟨r.ans, h.2.2⟩, ρ) else none := by
  simp only [walkO, ask, OptionT.run_lift]
  refine (walk_query_bind (S := S) q (fun a => pure (some a)) τ).trans ?_
  rcases τ with _ | ⟨r, ρ⟩
  · rfl
  · simp only
    split <;> rfl

theorem walkO_ite {α : Type} (p : Prop) [Decidable p] (mx my : Den S w α) (τ : Transcript ι w) :
    walkO S (if p then mx else my) τ = if p then walkO S mx τ else walkO S my τ := by
  split <;> rfl

theorem walkO_dite {α : Type} (p : Prop) [Decidable p] (mx : p → Den S w α) (my : ¬ p → Den S w α)
    (τ : Transcript ι w) :
    walkO S (if h : p then mx h else my h) τ =
      if h : p then walkO S (mx h) τ else walkO S (my h) τ := by
  split <;> rfl

end walk

/-! ## The replay implementation -/

open Classical in
/-- **The replay implementation**: Caliper's deterministic implementation whose hidden state
is the rest of a transcript. -/
noncomputable def replayD : DImpl ι (Transcript ι w) w := fun o x τ =>
  match τ with
  | [] => none
  | r :: ρ => if r.o = o ∧ r.arg = x then some (r.ans, ρ) else none

theorem replayD_replay_append (τ ρ : Transcript ι w) :
    (replayD : DImpl ι (Transcript ι w) w).replay (τ ++ ρ) τ = some ρ := by
  induction τ with
  | nil => rfl
  | cons q τ ih =>
    rw [DImpl.replay_cons]
    simp only [List.cons_append, replayD, and_self, ↓reduceIte]
    exact ih

theorem replayD_replay_eq_some {τ₀ τ ρ : Transcript ι w}
    (h : (replayD : DImpl ι (Transcript ι w) w).replay τ₀ τ = some ρ) : τ₀ = τ ++ ρ := by
  induction τ generalizing τ₀ with
  | nil => simpa [eq_comm] using h
  | cons q τ ih =>
    rw [DImpl.replay_cons] at h
    rcases τ₀ with _ | ⟨r, ρ₀⟩
    · simp [replayD] at h
    · simp only [replayD] at h
      by_cases hr : r.o = q.o ∧ r.arg = q.arg
      · simp only [hr, and_self, ↓reduceIte] at h
        by_cases ha : r.ans = q.ans
        · simp only [ha, ↓reduceIte] at h
          have hrq : r = q := by
            cases r; cases q
            simp only at hr ha
            obtain ⟨rfl, rfl⟩ := hr
            rw [ha]
          rw [hrq, ih h, List.cons_append]
        · simp [ha] at h
      · simp [hr] at h

end CaliperVCVio

namespace CaliperVCVio
open Caliper
variable {ι : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

theorem leaf_iff (B cost : ℕ) (s₀ : State w) (d₀ p₀ : ℤ) (τ τ' ρ : Transcript ι w)
    (s' : State w) (t : ℕ) (d p : ℤ) :
    walkO S (tick S B cost s₀ d₀ p₀) τ = some (some (τ', s', t, d, p), ρ) ↔
      (some (s₀, τ, [], cost, d₀, p₀) : Option (RunResult ι (Transcript ι w) w)) =
        some (s', ρ, τ', t, d, p) ∧ t ≤ B := by
  rw [walkO_tick]
  by_cases h : cost ≤ B
  · simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, -⟩; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
      false_iff, not_and]
    rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact h

theorem stop_iff {B : ℕ} {τ τ' ρ : Transcript ι w} {s' : State w} {t : ℕ} {d p : ℤ} :
    walkO S (stop S : Den S w (Res ι w)) τ = some (some (τ', s', t, d, p), ρ) ↔
      (none : Option (RunResult ι (Transcript ι w) w)) = some (s', ρ, τ', t, d, p) ∧ t ≤ B := by
  simp

theorem pure_iff {τ τ' ρ τ₀ : Transcript ι w} {s' s₀ : State w} {t t₀ : ℕ} {d p d₀ p₀ : ℤ} :
    walkO S (pure (τ₀, s₀, t₀, d₀, p₀) : Den S w (Res ι w)) τ = some (some (τ', s', t, d, p), ρ) ↔
      τ₀ = τ' ∧ s₀ = s' ∧ t₀ = t ∧ d₀ = d ∧ p₀ = p ∧ τ = ρ := by
  simp only [walkO_pure, Option.some.injEq, Prod.mk.injEq]
  tauto

/-- **Walking the denotation is running the interpreter against the replay implementation,
within the clock.** A walk of the clock-`B`, fuel-`n` denotation along `τ` succeeds with
transcript `τ'` and outcome `(s', t, d, p)`, leaving `ρ` unconsumed, exactly when Caliper's
interpreter `run` at fuel `n`, replaying `τ`, returns that result, and `t ≤ B`. -/
theorem walk_denote_iff : ∀ (n B : ℕ) (c : Stmt ι w) (s : State w) (τ τ' ρ : Transcript ι w)
    (s' : State w) (t : ℕ) (d p : ℤ),
    walkO S (denote S C n B c s) τ = some (some (τ', s', t, d, p), ρ) ↔
      run S C replayD n c s τ = some (s', ρ, τ', t, d, p) ∧ t ≤ B := by
  intro n
  induction n with
  | zero => intro B c s τ τ' ρ s' t d p; exact stop_iff
  | succ f ih =>
    intro B c s τ τ' ρ s' t d p
    cases c with
    | skip =>
      show walkO S (pure ([], s, 0, 0, 0)) τ = _ ↔ _
      rw [pure_iff]
      simp only [run, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Nat.zero_le _⟩
      · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, -⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | imm => exact leaf_iff ..
    | mov => exact leaf_iff ..
    | un => exact leaf_iff ..
    | bin => exact leaf_iff ..
    | memAlloc => exact leaf_iff ..
    | memAllocI => exact leaf_iff ..
    | memFree => exact leaf_iff ..
    | memLen => exact leaf_iff ..
    | memPop => exact leaf_iff ..
    | memLoad d' b i =>
      by_cases h : (s.regs i).toNat < (s.bufs b).size
      · show walkO S (if h : _ then _ else _) τ = _ ↔ (if h : _ then _ else _) = _ ∧ _
        simp only [h, ↓reduceDIte]
        exact leaf_iff ..
      · show walkO S (if h : _ then _ else _) τ = _ ↔ (if h : _ then _ else _) = _ ∧ _
        simp only [h, ↓reduceDIte]
        exact stop_iff
    | memStore b i src =>
      by_cases h : (s.regs i).toNat < (s.bufs b).size
      · show walkO S (if h : _ then _ else _) τ = _ ↔ (if h : _ then _ else _) = _ ∧ _
        simp only [h, ↓reduceDIte]
        exact leaf_iff ..
      · show walkO S (if h : _ then _ else _) τ = _ ↔ (if h : _ then _ else _) = _ ∧ _
        simp only [h, ↓reduceDIte]
        exact stop_iff
    | memPush b src =>
      by_cases h : (s.bufs b).size < s.caps b
      · show walkO S (if _ then _ else _) τ = _ ↔ (if _ then _ else _) = _ ∧ _
        simp only [h, ↓reduceIte]
        exact leaf_iff ..
      · show walkO S (if _ then _ else _) τ = _ ↔ (if _ then _ else _) = _ ∧ _
        simp only [h, ↓reduceIte]
        exact stop_iff
    | query o dsts args =>
      rw [denote_query, run_query]
      by_cases h : args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧ 1 ≤ B
      · have h3 : args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup :=
          ⟨h.1, h.2.1, h.2.2.1⟩
        rw [dite_eq_left_of_eq_true (eq_true h), ite_eq_left h3]
        rw [map_eq_pure_bind, walkO_bind_eq_some]
        constructor
        · rintro ⟨a, ρ₁, ha, h2⟩
          rw [walkO_ask] at ha
          rcases τ with _ | ⟨r, ρ'⟩
          · cases ha
          · simp only at ha
            split at ha
            · rename_i hr
              simp only [Option.some.injEq, Prod.mk.injEq] at ha
              obtain ⟨ha1, rfl⟩ := ha
              obtain rfl := Option.some.inj ha1
              rw [pure_iff] at h2
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h2
              have hr2 : r.arg = args.map s.regs := hr.2.1
              refine ⟨?_, h.2.2.2⟩
              simp [replayD, hr.1, hr2, hr.2.2]
            · cases ha
        · rintro ⟨hrun, -⟩
          rcases τ with _ | ⟨r, ρ'⟩
          · simp [replayD] at hrun
          · simp only [replayD] at hrun
            by_cases hr : r.o = o ∧ r.arg = args.map s.regs
            · simp only [hr, and_self, ↓reduceIte] at hrun
              by_cases hl : r.ans.length = S.cod o
              · simp only [hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrun
                refine ⟨⟨r.ans, hl⟩, ρ', ?_, ?_⟩
                · rw [walkO_ask]
                  simp only
                  rw [dite_eq_left_of_eq_true (eq_true ⟨hr.1, hr.2, hl⟩)]
                · rw [pure_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              · simp [hl] at hrun
            · simp [hr] at hrun
      · rw [dite_eq_right_of_eq_false (eq_false h)]
        rw [stop_iff (B := B)]
        simp only [reduceCtorEq, false_and, false_iff, not_and]
        intro hrun ht
        split at hrun
        · rename_i h3
          split at hrun
          · split at hrun
            · simp only [Option.some.injEq, Prod.mk.injEq] at hrun
              obtain ⟨-, -, -, rfl, -, -⟩ := hrun
              exact h ⟨h3.1, h3.2.1, h3.2.2, ht⟩
            · cases hrun
          · cases hrun
        · cases hrun
    | seq c₁ c₂ =>
      show walkO S (denote S C f B c₁ s >>= _) τ = _ ↔ _
      rw [walkO_bind_eq_some]
      constructor
      · rintro ⟨⟨τ₁, s₁, t₁, d₁, p₁⟩, ρ₁, h₁, h₂⟩
        dsimp only at h₂
        rw [walkO_bind_eq_some] at h₂
        obtain ⟨⟨τ₂, s₂, t₂, d₂, p₂⟩, ρ₂, h₂, h₃⟩ := h₂
        rw [pure_iff] at h₃
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₃
        obtain ⟨r₁, ht₁⟩ := (ih _ _ _ _ _ _ _ _ _ _).mp h₁
        obtain ⟨r₂, ht₂⟩ := (ih _ _ _ _ _ _ _ _ _ _).mp h₂
        dsimp only at ht₁ ht₂ ⊢
        refine ⟨?_, by omega⟩
        simp only [run, r₁, r₂, Option.bind_eq_bind, Option.bind_some]
      · rintro ⟨hrun, ht⟩
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
        obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, ⟨s₂, st₂, τ₂, t₂, d₂, p₂⟩, h₂, hr⟩ := hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
        refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨h₁, by omega⟩, ?_⟩
        dsimp only
        rw [walkO_bind_eq_some]
        refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨h₂, by omega⟩, ?_⟩
        rw [pure_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | ifNZ r thn els =>
      by_cases hb : C.branch ≤ B
      · show walkO S (if _ then _ else _) τ = _ ↔ _
        rw [walkO_ite, ite_eq_left hb, walkO_bind_eq_some]
        constructor
        · rintro ⟨⟨τ₁, s₁, t₁, d₁, p₁⟩, ρ₁, h₁, h₂⟩
          dsimp only at h₂
          rw [pure_iff] at h₂
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₂
          obtain ⟨r₁, ht₁⟩ := (ih _ _ _ _ _ _ _ _ _ _).mp h₁
          refine ⟨?_, by omega⟩
          by_cases hz : s.regs r = 0
          · simp only [hz, ↓reduceIte] at r₁
            simp only [run, hz, ↓reduceIte, r₁, Option.bind_eq_bind, Option.bind_some]
          · simp only [hz, ↓reduceIte] at r₁
            simp only [run, hz, ↓reduceIte, r₁, Option.bind_eq_bind, Option.bind_some]
        · rintro ⟨hrun, ht⟩
          have key : ∃ t₁, run S C replayD f (if s.regs r = 0 then els else thn) s τ =
              some (s', ρ, τ', t₁, d, p) ∧ t = C.branch + t₁ := by
            by_cases hz : s.regs r = 0
            · simp only [run, hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff]
                at hrun ⊢
              obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, hr⟩ := hrun
              simp only [Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
              exact ⟨t₁, h₁, rfl⟩
            · simp only [run, hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff]
                at hrun ⊢
              obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, hr⟩ := hrun
              simp only [Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
              exact ⟨t₁, h₁, rfl⟩
          obtain ⟨t₁, h₁, rfl⟩ := key
          refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨h₁, by omega⟩, ?_⟩
          dsimp only
          rw [pure_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · show walkO S (if _ then _ else _) τ = _ ↔ _
        rw [walkO_ite, ite_eq_right hb, stop_iff (B := B)]
        simp only [reduceCtorEq, false_and, false_iff, not_and]
        intro hrun ht
        by_cases hz : s.regs r = 0
        · simp only [run, hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
          obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, -, hr⟩ := hrun
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          omega
        · simp only [run, hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
          obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, -, hr⟩ := hrun
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          omega
    | whileNZ g cc b =>
      show walkO S (denote S C f B g s >>= _) τ = _ ↔ _
      rw [walkO_bind_eq_some]
      constructor
      · rintro ⟨⟨τg, s₁, tg, dg, pg⟩, ρ₁, hg, h⟩
        dsimp only at h
        obtain ⟨rg, htg⟩ := (ih _ _ _ _ _ _ _ _ _ _).mp hg
        rw [walkO_ite] at h
        split at h
        · rename_i hbr
          rw [walkO_ite] at h
          split at h
          · rename_i hz
            rw [pure_iff] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
            refine ⟨?_, by omega⟩
            simp only [run, rg, hz, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
          · rename_i hz
            rw [walkO_bind_eq_some] at h
            obtain ⟨⟨τb, s₂, tb, db, pb⟩, ρ₂, hb, h⟩ := h
            dsimp only at h
            rw [walkO_bind_eq_some] at h
            obtain ⟨⟨τl, s₃, tl, dl, pl⟩, ρ₃, hl, h⟩ := h
            rw [pure_iff] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨rb, htb⟩ := (ih _ _ _ _ _ _ _ _ _ _).mp hb
            obtain ⟨rl, htl⟩ := (ih _ _ _ _ _ _ _ _ _ _).mp hl
            dsimp only at htg htb htl ⊢
            refine ⟨?_, by omega⟩
            simp only [run, rg, hz, rb, rl, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
        · simp at h
      · rintro ⟨hrun, ht⟩
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
        obtain ⟨⟨s₁, st₁, τg, tg, dg, pg⟩, hg, hrun⟩ := hrun
        dsimp only at hrun
        split at hrun
        · rename_i hz
          simp only [Option.some.injEq, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hrun
          refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨hg, by omega⟩, ?_⟩
          dsimp only
          rw [walkO_ite, ite_eq_left (by omega), walkO_ite, ite_eq_left hz, pure_iff]
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rename_i hz
          simp only [Option.bind_eq_some_iff] at hrun
          obtain ⟨⟨s₂, st₂, τb, tb, db, pb⟩, hb, ⟨s₃, st₃, τl, tl, dl, pl⟩, hl, hr⟩ := hrun
          simp only [Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
          refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨hg, by omega⟩, ?_⟩
          dsimp only
          rw [walkO_ite, ite_eq_left (by omega), walkO_ite, ite_eq_right hz, walkO_bind_eq_some]
          refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨hb, by omega⟩, ?_⟩
          dsimp only
          rw [walkO_bind_eq_some]
          refine ⟨_, _, (ih _ _ _ _ _ _ _ _ _ _).mpr ⟨hl, by omega⟩, ?_⟩
          rw [pure_iff]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Soundness, completeness and monotonicity of the walk -/

/-- **Soundness.** A successful walk is a real execution within the clock, on a prefix of the
walked transcript. -/
theorem walk_denote_sound {n B : ℕ} {c : Stmt ι w} {s : State w} {τ τ' ρ : Transcript ι w}
    {s' : State w} {t : ℕ} {d p : ℤ}
    (h : walkO S (denote S C n B c s) τ = some (some (τ', s', t, d, p), ρ)) :
    τ = τ' ++ ρ ∧ Exec S C c s τ' s' t d p ∧ t ≤ B := by
  obtain ⟨hrun, ht⟩ := (walk_denote_iff n B c s τ τ' ρ s' t d p).mp h
  obtain ⟨he, hr⟩ := run_sound n hrun
  exact ⟨replayD_replay_eq_some hr, he, ht⟩

/-- **Monotonicity.** More fuel never loses a successful walk. -/
theorem walk_denote_mono {n m B : ℕ} (hnm : n ≤ m) {c : Stmt ι w} {s : State w}
    {τ τ' ρ : Transcript ι w} {s' : State w} {t : ℕ} {d p : ℤ}
    (h : walkO S (denote S C n B c s) τ = some (some (τ', s', t, d, p), ρ)) :
    walkO S (denote S C m B c s) τ = some (some (τ', s', t, d, p), ρ) := by
  obtain ⟨hrun, ht⟩ := (walk_denote_iff n B c s τ τ' ρ s' t d p).mp h
  exact (walk_denote_iff m B c s τ τ' ρ s' t d p).mpr ⟨run_mono hnm hrun, ht⟩

/-- **Completeness.** Every execution within the clock is found by the walk with enough
fuel, along any extension of its transcript. -/
theorem walk_denote_complete {B : ℕ} {c : Stmt ι w} {s s' : State w} {τ' : Transcript ι w}
    {t : ℕ} {d p : ℤ} (he : Exec S C c s τ' s' t d p) (ht : t ≤ B) (ρ : Transcript ι w) :
    ∃ n₀, ∀ n ≥ n₀,
      walkO S (denote S C n B c s) (τ' ++ ρ) = some (some (τ', s', t, d, p), ρ) := by
  obtain ⟨n₀, hn₀⟩ := run_complete (H := replayD) he (replayD_replay_append τ' ρ)
  exact ⟨n₀, fun n hn => (walk_denote_iff n B c s _ τ' ρ s' t d p).mpr ⟨run_mono hn hn₀, ht⟩⟩

/-! ## An explicit fuel bound -/

/-- The nesting depth of a statement: what the interpreter's fuel pays for besides loop
iterations. -/
def _root_.Caliper.Stmt.depth : Stmt ι w → ℕ
  | .seq a b => max a.depth b.depth + 1
  | .ifNZ _ a b => max a.depth b.depth + 1
  | .whileNZ g _ b => max g.depth b.depth + 1
  | _ => 0

/-- **Interpreter completeness with an explicit fuel bound.** With a priced branch
(`1 ≤ C.branch`, part of `CostModel.Admissible`), every loop iteration costs time, so fuel
`depth c + t + 1` finds every execution of time `t`. -/
theorem run_complete_fuel {σ : Type} {H : DImpl ι σ w} (hbr : 1 ≤ C.branch) {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (he : Exec S C c s τ s' t d p) :
    ∀ {st st' : σ}, H.replay st τ = some st' →
      run S C H (c.depth + t + 1) c s st = some (s', st', τ, t, d, p) := by
  induction he with
  | skip => intro st st' hr; cases hr; rfl
  | @seq c₁ c₂ _ _ _ _ _ t₁ _ _ t₂ _ _ _ _ ih₁ ih₂ =>
    intro st st' hr
    rw [DImpl.replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨st₁, hr₁, hr₂⟩ := hr
    have h₁ := run_mono (show c₁.depth + t₁ + 1 ≤ max c₁.depth c₂.depth + 1 + (t₁ + t₂) by omega)
      (ih₁ hr₁)
    have h₂ := run_mono (show c₂.depth + t₂ + 1 ≤ max c₁.depth c₂.depth + 1 + (t₁ + t₂) by omega)
      (ih₂ hr₂)
    show run S C H (max c₁.depth c₂.depth + 1 + (t₁ + t₂) + 1) _ _ st = _
    simp only [run, h₁, h₂, Option.bind_eq_bind, Option.bind_some]
  | @query o dsts args s ans ha hd hn hans =>
    intro st st' hr
    obtain ⟨f, hf⟩ := run_complete (H := H) (Exec.query (S := S) (C := C) (s := s) ha hd hn hans) hr
    rw [DImpl.replay_cons] at hr
    refine run_mono (show 1 ≤ _ by omega) ?_
    rw [run_query, ite_eq_left_iff.mpr (fun h => absurd ⟨ha, hd, hn⟩ h)]
    rcases hH : H o (args.map s.regs) st with _ | ⟨a, st₁⟩
    · simp only [hH] at hr; cases hr
    · simp only [hH] at hr
      split at hr
      · rename_i haa
        subst haa
        simp only [DImpl.replay_nil, Option.some.injEq] at hr
        subst hr
        simp [hans]
      · cases hr
  | @ifNZ_true c thn els _ _ _ t _ _ hc _ ih =>
    intro st st' hr
    have h := run_mono (show thn.depth + t + 1 ≤ max thn.depth els.depth + 1 + (C.branch + t) by
      omega) (ih hr)
    show run S C H (max thn.depth els.depth + 1 + (C.branch + t) + 1) _ _ st = _
    simp only [run, ite_eq_right hc, h, Option.bind_eq_bind, Option.bind_some]
  | @ifNZ_false c thn els _ _ _ t _ _ hc _ ih =>
    intro st st' hr
    have h := run_mono (show els.depth + t + 1 ≤ max thn.depth els.depth + 1 + (C.branch + t) by
      omega) (ih hr)
    show run S C H (max thn.depth els.depth + 1 + (C.branch + t) + 1) _ _ st = _
    simp only [run, hc, ↓reduceIte, h, Option.bind_eq_bind, Option.bind_some]
  | @while_done g cc b _ _ _ tg _ _ _ hc ih =>
    intro st st' hr
    have h := run_mono (show g.depth + tg + 1 ≤ max g.depth b.depth + 1 + (tg + C.branch) by
      omega) (ih hr)
    show run S C H (max g.depth b.depth + 1 + (tg + C.branch) + 1) _ _ st = _
    simp only [run, h, Option.bind_eq_bind, Option.bind_some, hc, ↓reduceIte]
  | @while_step g cc b _ _ _ _ _ _ _ tg _ _ tb _ _ tl _ _ _ hc _ _ ihg ihb ihl =>
    intro st st' hr
    rw [DImpl.replay_append, DImpl.replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨st₂, hr₁₂, hr₃⟩ := hr
    rw [Option.bind_eq_some_iff] at hr₁₂
    obtain ⟨st₁, hr₁, hr₂⟩ := hr₁₂
    have F : max g.depth b.depth + 1 + (tg + C.branch + tb + tl) =
      (Stmt.whileNZ g cc b).depth + (tg + C.branch + tb + tl) := rfl
    have hg := run_mono (show g.depth + tg + 1 ≤ max g.depth b.depth + 1 + (tg + C.branch + tb + tl)
      by omega) (ihg hr₁)
    have hb := run_mono (show b.depth + tb + 1 ≤ max g.depth b.depth + 1 + (tg + C.branch + tb + tl)
      by omega) (ihb hr₂)
    have hl := run_mono (show (Stmt.whileNZ g cc b).depth + tl + 1 ≤
      max g.depth b.depth + 1 + (tg + C.branch + tb + tl) by
        simp only [Stmt.depth]; omega) (ihl hr₃)
    show run S C H (max g.depth b.depth + 1 + (tg + C.branch + tb + tl) + 1) _ _ st = _
    simp only [run, hg, hb, hl, Option.bind_eq_bind, Option.bind_some, ite_eq_right hc]
  | _ => intro st st' hr; cases hr; simp [run, *]

/-- **Completeness with a uniform fuel bound**: fuel `depth c + B + 1` finds every execution
within the clock `B`. -/
theorem walk_denote_complete_fuel (hbr : 1 ≤ C.branch) {B : ℕ} {c : Stmt ι w}
    {s s' : State w} {τ' : Transcript ι w} {t : ℕ} {d p : ℤ} (he : Exec S C c s τ' s' t d p)
    (ht : t ≤ B) (ρ : Transcript ι w) {n : ℕ} (hn : c.depth + B + 1 ≤ n) :
    walkO S (denote S C n B c s) (τ' ++ ρ) = some (some (τ', s', t, d, p), ρ) :=
  (walk_denote_iff n B c s _ τ' ρ s' t d p).mpr
    ⟨run_mono (by omega) (run_complete_fuel hbr he (replayD_replay_append τ' ρ)), ht⟩

end CaliperVCVio
