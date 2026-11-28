import CaliperOracle.Logic
import Caliper.Probability

/-!
# Loops

The loop layer of the oracle prototype (design of record `docs/design/oracles.md` §3, §4.1,
G5; step 11 of §14).

* **Unfolding.** A loop is exactly one guard run followed by either a stop or a body run
  and the loop again: `Exec.whileNZ_iff` identifies the runs of `whileNZ g c b` with those
  of the unfolded `Stmt.loopStep g c b (whileNZ g c b)`, outcome for outcome. Hence the
  exact unfolding law `wpT_while`/`wp_while`, proved from `wpT_seq` with no new
  measure theory.
* **Truncation.** `wpWhileN … n f h` is the `n`-iteration approximant: it runs at most `n`
  guard evaluations and pays the cutoff observable `h` (on the accumulated outcome) when
  the budget is exhausted. With `h = 0` it is the expectation of the syntactic unrolling
  `Stmt.unroll g c b n` (`wp_unroll`), and **the loop's expectation is the supremum of its
  truncations** (`wp_whileNZ_eq_iSup`): every terminating run has finitely many
  iterations.
* **Park induction (G5).** `ProbTripleE.whileNZ`: an invariant, a guard verdict, and a
  finite state-dependent potential `V` that is a pre-fixed point of the loop's
  characteristic functional on the invariant. The time half (`ProbTripleE.whileNZ_time`)
  needs nothing more. The almost-sure half (`ProbTripleE.whileNZ_mass`) is *derived*,
  not assumed: with `1 ≤ C.branch` every completed iteration costs at least one tick, so
  the mass still running after `n` iterations is at most `V / n` (`wpWhileN` with cutoff
  `1` versus cutoff `time`), and the truncations' good mass tends to one.
* **Corollaries.** `ProbTriple.whileNZ_measure`, the surely decreasing variant (port of
  `Caliper.Triple.whileNZ_measure`), from the one-step rule `ProbTriple.whileNZ_unfold`;
  `ProbTriple.whileNZ_geom`, the constant-success-probability rule `K / q`, from the Park
  rule with a constant potential.

The first instance, `Caliper.retryZero` re-proved with the Park rule against the tape
instance `uniformImpl`, is in `CaliperOracle/Retry.lean`.
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι σ : Type} {w : ℕ} {S : OSpec ι} {C : OCost ι}

/-! ## Loop outcome arithmetic -/

/-- The outcome of a loop that stops after the guard run `rg`: one branch on top
(`Exec.while_done`). -/
def doneOut (C : OCost ι) (rg : Outcome w) : Outcome w :=
  (rg.1, rg.2.1 + C.branch, rg.2.2.1, rg.2.2.2)

/-- The outcome of a loop that runs the guard (`rg`), the body (`rb`) and then the rest of
the loop (`rl`): `Exec.while_step`'s arithmetic. -/
def stepOut (C : OCost ι) (rg rb rl : Outcome w) : Outcome w :=
  (rl.1, rg.2.1 + C.branch + rb.2.1 + rl.2.1, rg.2.2.1 + rb.2.2.1 + rl.2.2.1,
    max rg.2.2.2 (rg.2.2.1 + max rb.2.2.2 (rb.2.2.1 + rl.2.2.2)))

theorem seqOut_done (C : OCost ι) {rg : Outcome w} (h : rg.2.2.1 ≤ rg.2.2.2) :
    seqOut rg (rg.1, C.branch + 0, (0 : ℤ), (0 : ℤ)) = doneOut C rg := by
  obtain ⟨s, t, d, p⟩ := rg
  simp only [seqOut, doneOut, add_zero] at h ⊢
  rw [max_eq_left h]

theorem seqOut_step (C : OCost ι) (rg rb rl : Outcome w) :
    seqOut rg ((seqOut rb rl).1, C.branch + (seqOut rb rl).2.1, (seqOut rb rl).2.2) =
      stepOut C rg rb rl := by
  simp only [seqOut, stepOut]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> simp only <;> omega

/-! ## Unfolding, unrolling -/

/-- One unfolding of `whileNZ g c b`, continuing with `X`: run the guard; on a nonzero
verdict run the body and then `X`. With `X` the loop itself this is the loop
(`Exec.whileNZ_iff`). -/
def Stmt.loopStep (g : Stmt ι w) (c : Reg) (b X : Stmt ι w) : Stmt ι w :=
  .seq g (.ifNZ c (.seq b X) .skip)

/-- A statement with no terminating run from any state: reserve zero words for buffer
`0`, then push into it (`Exec.not_stuck`). It is the cutoff of a syntactic unrolling. -/
def Stmt.stuck : Stmt ι w := .seq (.memAllocI 0 0) (.memPush 0 0)

/-- The syntactic `n`-fold unrolling of `whileNZ g c b`: at most `n` guard evaluations,
then `stuck`. -/
def Stmt.unroll (g : Stmt ι w) (c : Reg) (b : Stmt ι w) : ℕ → Stmt ι w
  | 0 => Stmt.stuck
  | n + 1 => Stmt.loopStep g c b (Stmt.unroll g c b n)

theorem Exec.not_stuck {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ} :
    ¬ Exec S C (Stmt.stuck : Stmt ι w) s τ s' t d p := by
  intro h
  cases h with
  | seq h₁ h₂ =>
    cases h₁
    cases h₂ with
    | memPush h => simp at h

theorem Exec.loopStep_done {g b X : Stmt ι w} {c : Reg} {s s₁ : State w}
    {τg : Transcript ι w} {tg : ℕ} {dg pg : ℤ}
    (hg : Exec S C g s τg s₁ tg dg pg) (hz : s₁.regs c = 0) :
    Exec S C (Stmt.loopStep g c b X) s τg s₁ (tg + C.branch) dg pg := by
  have h := Exec.seq hg (Exec.ifNZ_false (thn := .seq b X) hz (Exec.skip (s := s₁)))
  simp only [List.append_nil, add_zero] at h
  rwa [max_eq_left hg.net_le_peak] at h

theorem Exec.loopStep_step {g b X : Stmt ι w} {c : Reg} {s s₁ s₂ s₃ : State w}
    {τg τb τl : Transcript ι w} {tg tb tl : ℕ} {dg pg db pb dl pl : ℤ}
    (hg : Exec S C g s τg s₁ tg dg pg) (hnz : s₁.regs c ≠ 0)
    (hb : Exec S C b s₁ τb s₂ tb db pb) (hX : Exec S C X s₂ τl s₃ tl dl pl) :
    Exec S C (Stmt.loopStep g c b X) s (τg ++ τb ++ τl) s₃ (tg + C.branch + tb + tl)
      (dg + db + dl) (max pg (dg + max pb (db + pl))) := by
  have h := Exec.seq hg (Exec.ifNZ_true (els := .skip) hnz (Exec.seq hb hX))
  rw [List.append_assoc, show tg + C.branch + tb + tl = tg + (C.branch + (tb + tl)) by omega,
    add_assoc]
  exact h

/-- Inversion of one unfolding. -/
theorem Exec.loopStep_cases {g b X : Stmt ι w} {c : Reg} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C (Stmt.loopStep g c b X) s τ s' t d p) :
    (∃ tg, Exec S C g s τ s' tg d p ∧ s'.regs c = 0 ∧ t = tg + C.branch) ∨
    (∃ (s₁ s₂ : State w) (τg τb τl : Transcript ι w) (tg tb tl : ℕ) (dg pg db pb dl pl : ℤ),
      Exec S C g s τg s₁ tg dg pg ∧ s₁.regs c ≠ 0 ∧ Exec S C b s₁ τb s₂ tb db pb ∧
      Exec S C X s₂ τl s' tl dl pl ∧ τ = τg ++ τb ++ τl ∧ t = tg + C.branch + tb + tl ∧
      d = dg + db + dl ∧ p = max pg (dg + max pb (db + pl))) := by
  unfold Stmt.loopStep at h
  cases h with
  | seq hg hi =>
    cases hi with
    | ifNZ_true hnz hs =>
      cases hs with
      | seq hb hX =>
        right
        exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hg, hnz, hb, hX,
          (List.append_assoc _ _ _).symm, by omega, by omega, rfl⟩
    | ifNZ_false hz hs =>
      cases hs
      left
      exact ⟨_, by simpa [max_eq_left hg.net_le_peak] using hg, hz, by omega⟩

/-- **Unfolding at the level of runs.** The runs of a loop are exactly the runs of its
one-step unfolding, with the same transcript, final state, time, net and peak. -/
theorem Exec.whileNZ_iff {g b : Stmt ι w} {c : Reg} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} :
    Exec S C (.whileNZ g c b) s τ s' t d p ↔
      Exec S C (Stmt.loopStep g c b (.whileNZ g c b)) s τ s' t d p := by
  constructor
  · intro h
    cases h with
    | while_done hg hz => exact Exec.loopStep_done hg hz
    | while_step hg hnz hb hl => exact Exec.loopStep_step hg hnz hb hl
  · intro h
    rcases Exec.loopStep_cases h with ⟨tg, hg, hz, rfl⟩ |
      ⟨s₁, s₂, τg, τb, τl, tg, tb, tl, dg, pg, db, pb, dl, pl, hg, hnz, hb, hl,
        rfl, rfl, rfl, rfl⟩
    · exact .while_done hg hz
    · exact .while_step hg hnz hb hl

/-- A run of an unrolling is a run of the loop. -/
theorem Exec.of_unroll {g b : Stmt ι w} {c : Reg} {n : ℕ} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C (Stmt.unroll g c b n) s τ s' t d p) :
    Exec S C (.whileNZ g c b) s τ s' t d p := by
  induction n generalizing s τ s' t d p with
  | zero => exact absurd h Exec.not_stuck
  | succ n ih =>
    rcases Exec.loopStep_cases h with ⟨tg, hg, hz, rfl⟩ |
      ⟨s₁, s₂, τg, τb, τl, tg, tb, tl, dg, pg, db, pb, dl, pl, hg, hnz, hb, hl,
        rfl, rfl, rfl, rfl⟩
    · exact .while_done hg hz
    · exact .while_step hg hnz hb (ih hl)

/-- Unrollings are monotone: a run within `n` iterations is a run within `n + 1`. -/
theorem Exec.unroll_succ {g b : Stmt ι w} {c : Reg} {n : ℕ} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C (Stmt.unroll g c b n) s τ s' t d p) :
    Exec S C (Stmt.unroll g c b (n + 1)) s τ s' t d p := by
  induction n generalizing s τ s' t d p with
  | zero => exact absurd h Exec.not_stuck
  | succ n ih =>
    rcases Exec.loopStep_cases h with ⟨tg, hg, hz, rfl⟩ |
      ⟨s₁, s₂, τg, τb, τl, tg, tb, tl, dg, pg, db, pb, dl, pl, hg, hnz, hb, hl,
        rfl, rfl, rfl, rfl⟩
    · exact Exec.loopStep_done hg hz
    · exact Exec.loopStep_step hg hnz hb (ih hl)

theorem Exec.unroll_mono {g b : Stmt ι w} {c : Reg} {n m : ℕ} (hnm : n ≤ m) {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C (Stmt.unroll g c b n) s τ s' t d p) :
    Exec S C (Stmt.unroll g c b m) s τ s' t d p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.unroll_succ

/-- **Every terminating run has finitely many iterations.** -/
theorem Exec.exists_unroll {g b : Stmt ι w} {c : Reg} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec S C (.whileNZ g c b) s τ s' t d p) :
    ∃ n, Exec S C (Stmt.unroll g c b n) s τ s' t d p := by
  have aux : ∀ {c' : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ},
      Exec S C c' s τ s' t d p → c' = .whileNZ g c b →
      ∃ n, Exec S C (Stmt.unroll g c b n) s τ s' t d p := by
    intro c' s s' τ t d p h
    induction h with
    | while_done hg hz _ =>
      intro hc
      cases hc
      exact ⟨1, Exec.loopStep_done hg hz⟩
    | while_step hg hnz hb _ _ _ ihl =>
      intro hc
      cases hc
      obtain ⟨n, hn⟩ := ihl rfl
      exact ⟨n + 1, Exec.loopStep_step hg hnz hb hn⟩
    | _ => intro hc; cases hc
  exact aux h rfl

/-! ## Outcomes and expectations of unfoldings -/

/-- Statements with the same runs from `s` on `τ` have the same outcome. -/
theorem res_congr_exec {c₁ c₂ : Stmt ι w} {s : State w} {τ : Transcript ι w}
    (h : ∀ s' t d p, Exec S C c₁ s τ s' t d p ↔ Exec S C c₂ s τ s' t d p) :
    res S C c₁ s τ = res S C c₂ s τ := by
  cases h₂ : res S C c₂ s τ with
  | none =>
    exact res_eq_none_iff'.mpr fun s' t d p he => res_eq_none_iff'.mp h₂ s' t d p ((h _ _ _ _).mp he)
  | some r => exact res_eq_some_iff.mpr ((h _ _ _ _).mpr (res_eq_some_iff.mp h₂))

theorem wpT_congr_res {I : Impl ι σ w} {c₁ c₂ : Stmt ι w} {s : State w} {σ₀ : σ}
    (h : ∀ τ, res S C c₁ s τ = res S C c₂ s τ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c₁ s σ₀ f = wpT S I C c₂ s σ₀ f := by
  unfold wpT
  simp only [h]

/-- A statement without runs has expectation zero. -/
theorem wpT_eq_zero_of_not_exec {I : Impl ι σ w} {c : Stmt ι w} {s : State w} {σ₀ : σ}
    (h : ∀ τ s' t d p, ¬ Exec S C c s τ s' t d p) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ f = 0 := by
  unfold wpT
  simp [res_eq_none_iff'.mpr (h _)]

/-- The expectation of one unfolding. -/
theorem wpT_loopStep (I : Impl ι σ w) (g : Stmt ι w) (c : Reg) (b X : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (Stmt.loopStep g c b X) s σ₀ f =
      wpT S I C g s σ₀ (fun τg rg σ₁ =>
        if rg.1.regs c = 0 then f τg (doneOut C rg) σ₁
        else wpT S I C b rg.1 σ₁ (fun τb rb σ₂ =>
          wpT S I C X rb.1 σ₂ (fun τl rl σ₃ => f (τg ++ τb ++ τl) (stepOut C rg rb rl) σ₃))) := by
  rw [Stmt.loopStep, wpT_seq]
  apply wpT_congr
  intro τg rg σ₁ hg
  by_cases hz : rg.1.regs c = 0
  · rw [wpT_ifNZ_false hz, wpT_skip, ite_eq_left_of_eq_true _ _ (eq_true hz), List.append_nil,
      seqOut_done C hg.net_le_peak]
  · rw [wpT_ifNZ_true hz, wpT_seq, ite_eq_right_of_eq_false _ _ (eq_false hz)]
    simp only [seqOut_step, List.append_assoc]

/-- **The loop unfolding law** (transcript-aware form). Exact: one guard run, then either
the stop (one branch on top) or a body run and the loop again, with `Exec.while_step`'s
arithmetic. No truncation, no termination assumption. -/
theorem wpT_while (I : Impl ι σ w) (g : Stmt ι w) (c : Reg) (b : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.whileNZ g c b) s σ₀ f =
      wpT S I C g s σ₀ (fun τg rg σ₁ =>
        if rg.1.regs c = 0 then f τg (doneOut C rg) σ₁
        else wpT S I C b rg.1 σ₁ (fun τb rb σ₂ =>
          wpT S I C (.whileNZ g c b) rb.1 σ₂
            (fun τl rl σ₃ => f (τg ++ τb ++ τl) (stepOut C rg rb rl) σ₃))) := by
  rw [← wpT_loopStep]
  exact wpT_congr_res (fun τ => res_congr_exec fun _ _ _ _ => Exec.whileNZ_iff) f

/-- **The loop unfolding law.** -/
theorem wp_while (I : Impl ι σ w) (g : Stmt ι w) (c : Reg) (b : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.whileNZ g c b) s σ₀ f =
      wp S I C g s σ₀ (fun rg σ₁ =>
        if rg.1.regs c = 0 then f (doneOut C rg) σ₁
        else wp S I C b rg.1 σ₁ (fun rb σ₂ =>
          wp S I C (.whileNZ g c b) rb.1 σ₂ (fun rl σ₃ => f (stepOut C rg rb rl) σ₃))) :=
  wpT_while I g c b s σ₀ (fun _ r σ' => f r σ')

theorem wp_loopStep (I : Impl ι σ w) (g : Stmt ι w) (c : Reg) (b X : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (Stmt.loopStep g c b X) s σ₀ f =
      wp S I C g s σ₀ (fun rg σ₁ =>
        if rg.1.regs c = 0 then f (doneOut C rg) σ₁
        else wp S I C b rg.1 σ₁ (fun rb σ₂ =>
          wp S I C X rb.1 σ₂ (fun rl σ₃ => f (stepOut C rg rb rl) σ₃))) :=
  wpT_loopStep I g c b X s σ₀ (fun _ r σ' => f r σ')

/-! ## Truncation -/

/-- The `n`-iteration approximant of `whileNZ g c b`. It evaluates the guard at most `n`
times; a stop pays `f` on the loop's outcome, and exhausting the budget pays the cutoff
`h` on the outcome accumulated so far (final state, time, net, peak of the completed
iterations). With `h = 0` it is the expectation of the unrolling `Stmt.unroll g c b n`
(`wp_unroll`); a cutoff `1` counts the mass still running, a cutoff `time` its elapsed
time. -/
noncomputable def wpWhileN (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (g : Stmt ι w) (c : Reg)
    (b : Stmt ι w) :
    ℕ → (Outcome w → σ → ℝ≥0∞) → (Outcome w → σ → ℝ≥0∞) → State w → σ → ℝ≥0∞
  | 0, _, h, s, σ₀ => h (s, 0, 0, 0) σ₀
  | n + 1, f, h, s, σ₀ => wp S I C g s σ₀ (fun rg σ₁ =>
      if rg.1.regs c = 0 then f (doneOut C rg) σ₁
      else wp S I C b rg.1 σ₁ (fun rb σ₂ =>
        wpWhileN S I C g c b n (fun rl => f (stepOut C rg rb rl))
          (fun rl => h (stepOut C rg rb rl)) rb.1 σ₂))

section truncation

variable {I : Impl ι σ w} {g b : Stmt ι w} {c : Reg}

@[simp] theorem wpWhileN_zero (f h : Outcome w → σ → ℝ≥0∞) (s : State w) (σ₀ : σ) :
    wpWhileN S I C g c b 0 f h s σ₀ = h (s, 0, 0, 0) σ₀ := rfl

theorem wpWhileN_succ (n : ℕ) (f h : Outcome w → σ → ℝ≥0∞) (s : State w) (σ₀ : σ) :
    wpWhileN S I C g c b (n + 1) f h s σ₀ = wp S I C g s σ₀ (fun rg σ₁ =>
      if rg.1.regs c = 0 then f (doneOut C rg) σ₁
      else wp S I C b rg.1 σ₁ (fun rb σ₂ =>
        wpWhileN S I C g c b n (fun rl => f (stepOut C rg rb rl))
          (fun rl => h (stepOut C rg rb rl)) rb.1 σ₂)) := rfl

/-- The truncation without cutoff is the expectation of the syntactic unrolling. -/
theorem wp_unroll (n : ℕ) (f : Outcome w → σ → ℝ≥0∞) (s : State w) (σ₀ : σ) :
    wp S I C (Stmt.unroll g c b n) s σ₀ f = wpWhileN S I C g c b n f (fun _ _ => 0) s σ₀ := by
  induction n generalizing f s σ₀ with
  | zero =>
    exact wpT_eq_zero_of_not_exec (fun _ _ _ _ _ => Exec.not_stuck) _
  | succ n ih =>
    rw [Stmt.unroll, wp_loopStep, wpWhileN_succ]
    simp only [ih]

private theorem tsum_iSup_nat_of_monotone {α : Type*} {f : α → ℕ → ℝ≥0∞}
    (hf : ∀ a, Monotone (f a)) : ∑' a, ⨆ n, f a n = ⨆ n, ∑' a, f a n := by
  rw [tsum_eq_iSup_sum]
  simp_rw [ENNReal.finsetSum_iSup_of_monotone hf]
  rw [iSup_comm]
  simp_rw [← tsum_eq_iSup_sum]

/-- The loop's expectation is the supremum of the expectations of its unrollings
(transcript-aware form): a terminating transcript of the loop is a terminating
transcript, with the same outcome, of every unrolling with enough iterations
(`Exec.exists_unroll`), and of no unrolling with fewer. -/
theorem wpT_whileNZ_eq_iSup_unroll (s : State w) (σ₀ : σ)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.whileNZ g c b) s σ₀ f = ⨆ n, wpT S I C (Stmt.unroll g c b n) s σ₀ f := by
  have hsub : ∀ n τ r, res S C (Stmt.unroll g c b n) s τ = some r →
      res S C (.whileNZ g c b) s τ = some r := fun n τ r h =>
    res_eq_some_iff.mpr (Exec.of_unroll (res_eq_some_iff.mp h))
  have hmono : ∀ τ (F : Outcome w → ℝ≥0∞),
      Monotone (fun n => ev (res S C (Stmt.unroll g c b n) s τ) F) := by
    intro τ F
    refine monotone_nat_of_le_succ fun n => ?_
    cases h : res S C (Stmt.unroll g c b n) s τ with
    | none => exact zero_le
    | some r =>
      rw [res_eq_some_iff.mpr (res_eq_some_iff.mp h).unroll_succ]
  have hres : ∀ τ (F : Outcome w → ℝ≥0∞),
      ev (res S C (.whileNZ g c b) s τ) F = ⨆ n, ev (res S C (Stmt.unroll g c b n) s τ) F := by
    intro τ F
    cases hL : res S C (.whileNZ g c b) s τ with
    | none =>
      have : ∀ n, res S C (Stmt.unroll g c b n) s τ = none := by
        intro n
        cases h : res S C (Stmt.unroll g c b n) s τ with
        | none => rfl
        | some r => rw [hsub n τ r h] at hL; cases hL
      simp [this]
    | some r =>
      obtain ⟨n₀, hn₀⟩ := Exec.exists_unroll (res_eq_some_iff.mp hL)
      apply le_antisymm
      · refine le_iSup_of_le n₀ ?_
        rw [res_eq_some_iff.mpr hn₀]
      · refine iSup_le fun n => ?_
        cases h : res S C (Stmt.unroll g c b n) s τ with
        | none => exact zero_le
        | some r' =>
          rw [hsub n τ r' h] at hL
          cases hL
          exact le_rfl
  unfold wpT
  simp_rw [hres, ENNReal.mul_iSup]
  rw [show (∑' τ, ∑' σ', ⨆ n, trace I σ₀ τ σ' *
      ev (res S C (Stmt.unroll g c b n) s τ) (fun r => f τ r σ')) =
      ∑' τ, ⨆ n, ∑' σ', trace I σ₀ τ σ' *
      ev (res S C (Stmt.unroll g c b n) s τ) (fun r => f τ r σ') from by
    congr 1; funext τ
    exact tsum_iSup_nat_of_monotone fun σ' n m hnm => by
      gcongr; exact hmono τ _ hnm]
  exact tsum_iSup_nat_of_monotone fun τ n m hnm =>
    tsum_le_tsum (fun σ' => mul_le_mul_right (hmono τ _ hnm) _)

/-- **The truncation lemma.** The expectation of a loop is the supremum of its
`n`-iteration truncations. -/
theorem wp_whileNZ_eq_iSup (s : State w) (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.whileNZ g c b) s σ₀ f = ⨆ n, wpWhileN S I C g c b n f (fun _ _ => 0) s σ₀ := by
  rw [wp, wpT_whileNZ_eq_iSup_unroll]
  congr 1; funext n
  exact wp_unroll n f s σ₀

theorem wpWhileN_le_wp (n : ℕ) (f : Outcome w → σ → ℝ≥0∞) (s : State w) (σ₀ : σ) :
    wpWhileN S I C g c b n f (fun _ _ => 0) s σ₀ ≤ wp S I C (.whileNZ g c b) s σ₀ f := by
  rw [wp_whileNZ_eq_iSup]
  exact le_iSup (fun n => wpWhileN S I C g c b n f (fun _ _ => 0) s σ₀) n

/-! ### Algebra of truncations -/

theorem wpWhileN_mono {n : ℕ} {f f' h h' : Outcome w → σ → ℝ≥0∞}
    (hf : ∀ r σ', f r σ' ≤ f' r σ') (hh : ∀ r σ', h r σ' ≤ h' r σ') (s : State w) (σ₀ : σ) :
    wpWhileN S I C g c b n f h s σ₀ ≤ wpWhileN S I C g c b n f' h' s σ₀ := by
  induction n generalizing f f' h h' s σ₀ with
  | zero => exact hh _ _
  | succ n ih =>
    rw [wpWhileN_succ, wpWhileN_succ]
    refine wp_mono fun rg σ₁ => ?_
    split_ifs
    · exact hf _ _
    · exact wp_mono fun rb σ₂ => ih (fun _ _ => hf _ _) (fun _ _ => hh _ _) _ _

theorem wpWhileN_add (n : ℕ) (f₁ f₂ h₁ h₂ : Outcome w → σ → ℝ≥0∞) (s : State w) (σ₀ : σ) :
    wpWhileN S I C g c b n (fun r σ' => f₁ r σ' + f₂ r σ') (fun r σ' => h₁ r σ' + h₂ r σ') s σ₀ =
      wpWhileN S I C g c b n f₁ h₁ s σ₀ + wpWhileN S I C g c b n f₂ h₂ s σ₀ := by
  induction n generalizing f₁ f₂ h₁ h₂ s σ₀ with
  | zero => rfl
  | succ n ih =>
    rw [wpWhileN_succ, wpWhileN_succ, wpWhileN_succ, ← wp_add]
    congr 1; funext rg σ₁
    split_ifs
    · rfl
    · rw [← wp_add]
      congr 1; funext rb σ₂
      exact ih _ _ _ _ _ _

theorem wpWhileN_const_mul (n : ℕ) (a : ℝ≥0∞) (f h : Outcome w → σ → ℝ≥0∞) (s : State w)
    (σ₀ : σ) :
    wpWhileN S I C g c b n (fun r σ' => a * f r σ') (fun r σ' => a * h r σ') s σ₀ =
      a * wpWhileN S I C g c b n f h s σ₀ := by
  induction n generalizing f h s σ₀ with
  | zero => rfl
  | succ n ih =>
    rw [wpWhileN_succ, wpWhileN_succ, ← wp_const_mul]
    congr 1; funext rg σ₁
    split_ifs
    · rfl
    · rw [← wp_const_mul]
      congr 1; funext rb σ₂
      exact ih _ _ _ _

/-- Kraft for truncations: total mass, cutoff included, is at most one. -/
theorem wpWhileN_one_le_one (n : ℕ) (s : State w) (σ₀ : σ) :
    wpWhileN S I C g c b n (fun _ _ => 1) (fun _ _ => 1) s σ₀ ≤ 1 := by
  induction n generalizing s σ₀ with
  | zero => exact le_rfl
  | succ n ih =>
    rw [wpWhileN_succ]
    refine wp_le_one fun rg σ₁ => ?_
    split_ifs
    · exact le_rfl
    · exact wp_le_one fun rb σ₂ => ih _ _

theorem wpWhileN_add_const_le (n : ℕ) (a : ℝ≥0∞) (f h : Outcome w → σ → ℝ≥0∞) (s : State w)
    (σ₀ : σ) :
    wpWhileN S I C g c b n (fun r σ' => a + f r σ') (fun r σ' => a + h r σ') s σ₀ ≤
      a + wpWhileN S I C g c b n f h s σ₀ := by
  rw [wpWhileN_add n (fun _ _ => a) f (fun _ _ => a) h]
  gcongr
  have e := wpWhileN_const_mul (S := S) (I := I) (C := C) (g := g) (c := c) (b := b) n a
    (fun _ _ => 1) (fun _ _ => 1) s σ₀
  simp only [mul_one] at e
  rw [e]
  calc a * wpWhileN S I C g c b n (fun _ _ => 1) (fun _ _ => 1) s σ₀ ≤ a * 1 := by
        gcongr; exact wpWhileN_one_le_one n s σ₀
    _ = a := mul_one a

end truncation

/-! ## Park induction -/

section park

variable {I : Impl ι σ w}

/-- Monotonicity almost surely: if `G` has mass one, observables need only be compared on
`G` (off it the mass is zero, so even `⊤` costs nothing). -/
theorem wp_le_of_ae {c : Stmt ι w} {s : State w} {σ₀ : σ} {G : Outcome w → σ → Prop}
    {f f' : Outcome w → σ → ℝ≥0∞} (hG : wp S I C c s σ₀ (fun r σ' => ind (G r σ')) = 1)
    (h : ∀ r σ', G r σ' → f r σ' ≤ f' r σ') : wp S I C c s σ₀ f ≤ wp S I C c s σ₀ f' := by
  classical
  have hbad := wp_ind_compl_eq_zero hG
  calc wp S I C c s σ₀ f ≤ wp S I C c s σ₀ (fun r σ' => f' r σ' + ⊤ * ind (¬ G r σ')) :=
        wp_mono fun r σ' => by
          by_cases hg : G r σ'
          · exact (h r σ' hg).trans le_self_add
          · rw [ind_true hg, mul_one, add_top]; exact le_top
    _ = wp S I C c s σ₀ f' := by rw [wp_add, wp_const_mul, hbad, mul_zero, add_zero]

theorem wp_add_const_le {c : Stmt ι w} {s : State w} {σ₀ : σ} (a : ℝ≥0∞)
    (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C c s σ₀ (fun r σ' => a + f r σ') ≤ a + wp S I C c s σ₀ f := by
  rw [wp_add]
  gcongr
  exact wp_const_le a

variable {g b : Stmt ι w} {c : Reg}

/-- The good event of the loop rule. -/
private abbrev loopGood (J : State w → σ → Prop) (c : Reg) (Dg Mg Mb : ℤ) (r : Outcome w)
    (σ' : σ) : Prop :=
  (J r.1 σ' ∧ r.1.regs c = 0) ∧ r.2.2.1 ≤ Dg ∧ r.2.2.2 ≤ max Mg (Dg + Mb)

/-- Truncations with cutoff `1` keep mass one on the invariant: the guard and body are
almost surely good, and a good iteration composes with a good rest of loop. -/
private theorem whileN_mass {Inv J : State w → σ → Prop} {Dg Mg Db Mb : ℤ}
    (hg : ∀ s st, Inv s st →
      wp S I C g s st (fun r σ' => ind (J r.1 σ' ∧ r.2.2.1 ≤ Dg ∧ r.2.2.2 ≤ Mg)) = 1)
    (hb : ∀ s st, J s st ∧ s.regs c ≠ 0 →
      wp S I C b s st (fun r σ' => ind (Inv r.1 σ' ∧ r.2.2.1 ≤ Db ∧ r.2.2.2 ≤ Mb)) = 1)
    (hmem : Dg + Db ≤ 0) (n : ℕ) : ∀ s st, Inv s st →
      1 ≤ wpWhileN S I C g c b n (fun r σ' => ind (loopGood J c Dg Mg Mb r σ'))
        (fun _ _ => 1) s st := by
  induction n with
  | zero => intro s st _; exact le_rfl
  | succ n ih =>
    intro s st hs
    rw [wpWhileN_succ]
    refine (le_of_eq (hg s st hs).symm).trans (wp_mono fun rg σ₁ => ?_)
    by_cases hgood : J rg.1 σ₁ ∧ rg.2.2.1 ≤ Dg ∧ rg.2.2.2 ≤ Mg
    swap
    · rw [ind_false hgood]; exact zero_le
    rw [ind_true hgood]
    obtain ⟨hJ, hdg, hpg⟩ := hgood
    split_ifs with hz
    · rw [ind_true]
      exact ⟨⟨hJ, hz⟩, hdg, le_max_of_le_left hpg⟩
    · refine (le_of_eq (hb rg.1 σ₁ ⟨hJ, hz⟩).symm).trans (wp_mono fun rb σ₂ => ?_)
      by_cases hgb : Inv rb.1 σ₂ ∧ rb.2.2.1 ≤ Db ∧ rb.2.2.2 ≤ Mb
      swap
      · rw [ind_false hgb]; exact zero_le
      rw [ind_true hgb]
      obtain ⟨hI, hdb, hpb⟩ := hgb
      refine (ih rb.1 σ₂ hI).trans (wpWhileN_mono (fun rl σ₃ => ind_mono ?_)
        (fun _ _ => le_rfl) _ _)
      rintro ⟨⟨hJl, hzl⟩, hdl, hpl⟩
      refine ⟨⟨hJl, hzl⟩, ?_, ?_⟩
      · show rg.2.2.1 + rb.2.2.1 + rl.2.2.1 ≤ Dg
        omega
      · show max rg.2.2.2 (rg.2.2.1 + max rb.2.2.2 (rb.2.2.1 + rl.2.2.2)) ≤ max Mg (Dg + Mb)
        omega

/-- **The Park bound on truncations.** With cutoff `time + V`, every truncation is
bounded by the potential: by induction on the budget, each completed iteration is paid for
by the guard's and body's expectation triples. -/
private theorem whileN_potential {Inv J : State w → σ → Prop} {V Vg Vb G : State w → σ → ℝ≥0∞}
    {Dg Mg Db Mb : ℤ}
    (hg : ProbTripleE S I C Inv g J Vg
      (fun s st => C.branch + if s.regs c = 0 then G s st else Vb s st) Dg Mg)
    (hb : ProbTripleE S I C (fun s st => J s st ∧ s.regs c ≠ 0) b Inv Vb V Db Mb)
    (hV : ∀ s st, Inv s st → Vg s st ≤ V s st) (n : ℕ) : ∀ s st, Inv s st →
      wpWhileN S I C g c b n (fun r σ' => (r.2.1 : ℝ≥0∞) + G r.1 σ')
        (fun r σ' => (r.2.1 : ℝ≥0∞) + V r.1 σ') s st ≤ V s st := by
  induction n with
  | zero => intro s st _; simp
  | succ n ih =>
    intro s st hs
    obtain ⟨hgm, hgt⟩ := hg s st hs
    rw [wpWhileN_succ]
    refine le_trans ?_ (hgt.trans (hV s st hs))
    refine wp_le_of_ae hgm fun rg σ₁ ⟨hJ, _, _⟩ => ?_
    split_ifs with hz
    · simp only [doneOut, Nat.cast_add, hz, ite_true]
      rw [add_assoc]
    · obtain ⟨hbm, hbt⟩ := hb rg.1 σ₁ ⟨hJ, hz⟩
      beta_reduce
      rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
      calc _ ≤ wp S I C b rg.1 σ₁ (fun rb σ₂ =>
              ((rg.2.1 + C.branch : ℕ) : ℝ≥0∞) + ((rb.2.1 : ℝ≥0∞) + V rb.1 σ₂)) := by
            refine wp_le_of_ae hbm fun rb σ₂ ⟨hI, _, _⟩ => ?_
            calc _ ≤ wpWhileN S I C g c b n
                  (fun rl σ₃ => ((rg.2.1 + C.branch + rb.2.1 : ℕ) : ℝ≥0∞) +
                    ((rl.2.1 : ℝ≥0∞) + G rl.1 σ₃))
                  (fun rl σ₃ => ((rg.2.1 + C.branch + rb.2.1 : ℕ) : ℝ≥0∞) +
                    ((rl.2.1 : ℝ≥0∞) + V rl.1 σ₃)) rb.1 σ₂ :=
                  wpWhileN_mono
                    (fun rl σ₃ => le_of_eq (by simp only [stepOut]; push_cast; ring))
                    (fun rl σ₃ => le_of_eq (by simp only [stepOut]; push_cast; ring)) _ _
              _ ≤ ((rg.2.1 + C.branch + rb.2.1 : ℕ) : ℝ≥0∞) +
                  wpWhileN S I C g c b n (fun r σ' => (r.2.1 : ℝ≥0∞) + G r.1 σ')
                    (fun r σ' => (r.2.1 : ℝ≥0∞) + V r.1 σ') rb.1 σ₂ :=
                  wpWhileN_add_const_le _ _ _ _ _ _
              _ ≤ ((rg.2.1 + C.branch + rb.2.1 : ℕ) : ℝ≥0∞) + V rb.1 σ₂ := by
                  gcongr; exact ih rb.1 σ₂ hI
              _ = _ := by push_cast; ring
        _ ≤ ((rg.2.1 + C.branch : ℕ) : ℝ≥0∞) + Vb rg.1 σ₁ := by
            refine (wp_add_const_le _ _).trans ?_
            gcongr
        _ = _ := by push_cast; ring

/-- **Counting iterations by time.** Each completed iteration costs at least one branch,
so the elapsed time at the cutoff is at least `n` times the mass still running. -/
private theorem whileN_count (hbr : 1 ≤ C.branch) (n : ℕ) : ∀ s st,
    (n : ℝ≥0∞) * wpWhileN S I C g c b n (fun _ _ => 0) (fun _ _ => 1) s st ≤
      wpWhileN S I C g c b n (fun _ _ => 0) (fun r _ => (r.2.1 : ℝ≥0∞)) s st := by
  induction n with
  | zero => intro s st; simp
  | succ n ih =>
    intro s st
    rw [wpWhileN_succ, wpWhileN_succ, ← wp_const_mul]
    refine wp_mono fun rg σ₁ => ?_
    split_ifs with hz
    · simp
    · rw [← wp_const_mul]
      refine wp_mono fun rb σ₂ => ?_
      set a : ℕ := rg.2.1 + C.branch + rb.2.1 with ha
      have ha1 : (1 : ℝ≥0∞) ≤ a := Nat.one_le_cast.mpr (by omega)
      have h1 := wpWhileN_add (S := S) (I := I) (C := C) (g := g) (c := c) (b := b) n
        (fun _ _ => (a : ℝ≥0∞) * 0) (fun _ _ => 0) (fun _ _ => (a : ℝ≥0∞) * 1)
        (fun r _ => (r.2.1 : ℝ≥0∞)) rb.1 σ₂
      have h2 := wpWhileN_const_mul (S := S) (I := I) (C := C) (g := g) (c := c) (b := b) n
        (a : ℝ≥0∞) (fun _ _ => 0) (fun _ _ => 1) rb.1 σ₂
      simp only [mul_zero, mul_one, add_zero] at h1 h2
      calc ((n + 1 : ℕ) : ℝ≥0∞) *
            wpWhileN S I C g c b n (fun _ _ => 0) (fun _ _ => 1) rb.1 σ₂
          = 1 * wpWhileN S I C g c b n (fun _ _ => 0) (fun _ _ => 1) rb.1 σ₂ +
            (n : ℝ≥0∞) * wpWhileN S I C g c b n (fun _ _ => 0) (fun _ _ => 1) rb.1 σ₂ := by
            push_cast; ring
        _ ≤ (a : ℝ≥0∞) * wpWhileN S I C g c b n (fun _ _ => 0) (fun _ _ => 1) rb.1 σ₂ +
            wpWhileN S I C g c b n (fun _ _ => 0) (fun r _ => (r.2.1 : ℝ≥0∞)) rb.1 σ₂ := by
            gcongr
            exact ih rb.1 σ₂
        _ = wpWhileN S I C g c b n (fun _ _ => 0) (fun r _ => (a : ℝ≥0∞) + r.2.1) rb.1 σ₂ := by
            rw [h1, h2]
        _ ≤ _ := wpWhileN_mono (fun _ _ => le_rfl)
            (fun rl _ => le_of_eq (by simp only [stepOut, ha]; push_cast; ring)) _ _

end park

namespace ProbTripleE

variable {I : Impl ι σ w} {g body : Stmt ι w} {r : Reg}

/-- **Park bound for loops (time half).** If the potential `V` dominates, on the
invariant, the guard's pre-expectation `Vg`, and `V` pays for one more iteration (the
guard's post-expectation is one branch plus `G` on a stop or the body's pre-expectation
`Vb` otherwise; the body's post-expectation is `V` again), then `V` bounds the loop's
expected time plus post-expectation. No termination hypothesis: this is a bound on
terminating mass only, from the truncation lemma. -/
theorem whileNZ_time {Inv J : State w → σ → Prop} {V Vg Vb G : State w → σ → ℝ≥0∞}
    {Dg Mg Db Mb : ℤ}
    (hg : ProbTripleE S I C Inv g J Vg
      (fun s st => C.branch + if s.regs r = 0 then G s st else Vb s st) Dg Mg)
    (hb : ProbTripleE S I C (fun s st => J s st ∧ s.regs r ≠ 0) body Inv Vb V Db Mb)
    (hV : ∀ s st, Inv s st → Vg s st ≤ V s st) :
    ∀ s st, Inv s st →
      wp S I C (.whileNZ g r body) s st (fun r σ' => (r.2.1 : ℝ≥0∞) + G r.1 σ') ≤ V s st := by
  intro s st hs
  rw [wp_whileNZ_eq_iSup]
  exact iSup_le fun n => (wpWhileN_mono (fun _ _ => le_rfl) (fun _ _ => zero_le) _ _).trans
    (whileN_potential hg hb hV n s st hs)

/-- **Almost-sure termination of loops, derived (G5).** Under the hypotheses of the Park
bound, a finite potential on the invariant, a branch price of at least one, and memory
reused per iteration (`Dg + Db ≤ 0`), the loop terminates almost surely in a state where
the guard's postcondition holds with a zero verdict, within net `Dg` and peak
`max Mg (Dg + Mb)`. Termination is not assumed: the mass still running after `n`
iterations is at most `V / n` (`whileN_count`, `whileN_potential`), and the truncations'
good mass makes up the rest (`whileN_mass`). -/
theorem whileNZ_mass (hbr : 1 ≤ C.branch) {Inv J : State w → σ → Prop}
    {V Vg Vb G : State w → σ → ℝ≥0∞} {Dg Mg Db Mb : ℤ}
    (hg : ProbTripleE S I C Inv g J Vg
      (fun s st => C.branch + if s.regs r = 0 then G s st else Vb s st) Dg Mg)
    (hb : ProbTripleE S I C (fun s st => J s st ∧ s.regs r ≠ 0) body Inv Vb V Db Mb)
    (hV : ∀ s st, Inv s st → Vg s st ≤ V s st)
    (hfin : ∀ s st, Inv s st → V s st ≠ ⊤)
    (hmem : Dg + Db ≤ 0) :
    ∀ s st, Inv s st →
      wp S I C (.whileNZ g r body) s st (fun r' σ' =>
        ind ((J r'.1 σ' ∧ r'.1.regs r = 0) ∧ r'.2.2.1 ≤ Dg ∧ r'.2.2.2 ≤ max Mg (Dg + Mb))) = 1 := by
  intro s st hs
  set R : ℕ → ℝ≥0∞ := fun n =>
    wpWhileN S I C g r body n (fun _ _ => 0) (fun _ _ => 1) s st with hR
  -- Mass: good truncated mass plus running mass is at least one.
  have hM : ∀ n, 1 ≤ wp S I C (.whileNZ g r body) s st (fun r' σ' =>
      ind (loopGood J r Dg Mg Mb r' σ')) + R n := by
    intro n
    have e := wpWhileN_add (S := S) (I := I) (C := C) (g := g) (c := r) (b := body) n
      (fun r' σ' => ind (loopGood J r Dg Mg Mb r' σ')) (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => 1) s st
    simp only [add_zero, zero_add] at e
    calc (1 : ℝ≥0∞) ≤ wpWhileN S I C g r body n (fun r' σ' => ind (loopGood J r Dg Mg Mb r' σ'))
          (fun _ _ => 1) s st :=
          whileN_mass (fun s st h => (hg s st h).1) (fun s st h => (hb s st h).1) hmem n s st hs
      _ = _ := e
      _ ≤ _ := by gcongr; exact wpWhileN_le_wp n _ s st
  -- Running mass: at most `V / n`.
  have hRn : ∀ n : ℕ, (n : ℝ≥0∞) * R n ≤ V s st := fun n =>
    (whileN_count hbr n s st).trans ((wpWhileN_mono (fun _ _ => zero_le)
      (fun _ _ => le_self_add) s st).trans (whileN_potential hg hb hV n s st hs))
  apply le_antisymm (wp_le_one fun _ _ => ind_le_one _)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using hε.ne'
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top (hfin s st hs) hε0)
  have hVn : V s st < n * ε := (ENNReal.div_lt_iff (Or.inl hε0) (Or.inl ENNReal.coe_ne_top)).mp hn
  have hRε : R n ≤ ε := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_right hc.le (n : ℝ≥0∞)
    exact absurd ((this.trans (hRn n)).trans_lt hVn) (lt_irrefl _)
  exact (hM n).trans (by gcongr)

/-- **The loop rule (G5): Park induction on a finite state-dependent potential.**
Invariant `Inv`; the guard establishes `J` and leaves its verdict in `r`; the body
re-establishes `Inv` from `J` and a nonzero verdict. The potential `V` must dominate the
guard's pre-expectation `Vg` and be finite on the invariant; the guard's post-expectation
is one branch plus the loop's post-expectation `G` (on a stop) or the body's
pre-expectation `Vb` (otherwise); the body's post-expectation is `V`. With `1 ≤ C.branch`
and memory reused per iteration, almost-sure termination is derived
(`whileNZ_mass`) and the expected time plus `G` is at most `V` (`whileNZ_time`). The
potential may read the hidden oracle state, e.g. `V st = K / ε(st)` for a
rewind-until-success extractor. -/
protected theorem whileNZ (hbr : 1 ≤ C.branch) {Inv J : State w → σ → Prop}
    (V Vg Vb G : State w → σ → ℝ≥0∞) {Dg Mg Db Mb : ℤ}
    (hg : ProbTripleE S I C Inv g J Vg
      (fun s st => C.branch + if s.regs r = 0 then G s st else Vb s st) Dg Mg)
    (hb : ProbTripleE S I C (fun s st => J s st ∧ s.regs r ≠ 0) body Inv Vb V Db Mb)
    (hV : ∀ s st, Inv s st → Vg s st ≤ V s st)
    (hfin : ∀ s st, Inv s st → V s st ≠ ⊤)
    (hmem : Dg + Db ≤ 0) :
    ProbTripleE S I C Inv (.whileNZ g r body) (fun s st => J s st ∧ s.regs r = 0) V G Dg
      (max Mg (Dg + Mb)) := fun s st hs =>
  ⟨whileNZ_mass hbr hg hb hV hfin hmem s st hs, whileNZ_time hg hb hV s st hs⟩

end ProbTripleE

/-! ## The one-step rule and the surely decreasing variant -/

namespace ProbTriple

variable {I : Impl ι σ w} {g body : Stmt ι w} {r : Reg}

/-- **One unfolding of a loop**, as a rule: a guard triple, a stop that establishes `Q`,
a body triple, and a triple for the rest of the loop from the body's postcondition. Net
and peak take the worse of the two cases. -/
theorem whileNZ_unfold {P J K Q : State w → σ → Prop} {Tg Tb Tl : ℝ≥0∞}
    {Dg Mg Db Mb Dl Ml : ℤ}
    (hg : ProbTriple S I C P g J Tg Dg Mg)
    (hdone : ∀ s st, J s st → s.regs r = 0 → Q s st)
    (hb : ProbTriple S I C (fun s st => J s st ∧ s.regs r ≠ 0) body K Tb Db Mb)
    (hl : ProbTriple S I C K (.whileNZ g r body) Q Tl Dl Ml) :
    ProbTriple S I C P (.whileNZ g r body) Q (Tg + C.branch + (Tb + Tl))
      (max Dg (Dg + Db + Dl)) (max Mg (Dg + max Mb (Db + Ml))) := by
  intro s st hs
  obtain ⟨hgm, hgt⟩ := hg s st hs
  constructor
  · apply le_antisymm (wp_le_one fun _ _ => ind_le_one _)
    rw [wp_while]
    refine (le_of_eq hgm.symm).trans (wp_mono fun rg σ₁ => ?_)
    by_cases hgood : J rg.1 σ₁ ∧ rg.2.2.1 ≤ Dg ∧ rg.2.2.2 ≤ Mg
    swap
    · rw [ind_false hgood]; exact zero_le
    rw [ind_true hgood]
    obtain ⟨hJ, hdg, hpg⟩ := hgood
    split_ifs with hz
    · rw [ind_true]
      exact ⟨hdone _ _ hJ hz, le_max_of_le_left hdg, le_max_of_le_left hpg⟩
    · obtain ⟨hbm, -⟩ := hb rg.1 σ₁ ⟨hJ, hz⟩
      refine (le_of_eq hbm.symm).trans (wp_mono fun rb σ₂ => ?_)
      by_cases hgb : K rb.1 σ₂ ∧ rb.2.2.1 ≤ Db ∧ rb.2.2.2 ≤ Mb
      swap
      · rw [ind_false hgb]; exact zero_le
      rw [ind_true hgb]
      obtain ⟨hK, hdb, hpb⟩ := hgb
      refine (le_of_eq (hl rb.1 σ₂ hK).1.symm).trans (wp_mono fun rl σ₃ => ind_mono ?_)
      rintro ⟨hQ, hdl, hpl⟩
      refine ⟨hQ, ?_, ?_⟩
      · show rg.2.2.1 + rb.2.2.1 + rl.2.2.1 ≤ max Dg (Dg + Db + Dl)
        omega
      · show max rg.2.2.2 (rg.2.2.1 + max rb.2.2.2 (rb.2.2.1 + rl.2.2.2)) ≤
          max Mg (Dg + max Mb (Db + Ml))
        omega
  · rw [wp_while]
    calc _ ≤ wp S I C g s st (fun rg _ => (rg.2.1 : ℝ≥0∞) + (C.branch + (Tb + Tl))) := by
          refine wp_le_of_ae hgm fun rg σ₁ ⟨hJ, _, _⟩ => ?_
          split_ifs with hz
          · simp only [doneOut, Nat.cast_add]
            gcongr
            exact le_self_add
          · obtain ⟨hbm, hbt⟩ := hb rg.1 σ₁ ⟨hJ, hz⟩
            calc _ ≤ wp S I C body rg.1 σ₁ (fun rb _ =>
                    ((rg.2.1 + C.branch : ℕ) : ℝ≥0∞) + ((rb.2.1 : ℝ≥0∞) + Tl)) := by
                  refine wp_le_of_ae hbm fun rb σ₂ ⟨hK, _, _⟩ => ?_
                  calc _ = wp S I C (.whileNZ g r body) rb.1 σ₂ (fun rl _ =>
                          ((rg.2.1 + C.branch + rb.2.1 : ℕ) : ℝ≥0∞) + rl.2.1) := by
                        congr 1; funext rl σ₃; simp only [stepOut]; push_cast; ring
                    _ ≤ ((rg.2.1 + C.branch + rb.2.1 : ℕ) : ℝ≥0∞) + Tl := by
                        refine (wp_add_const_le _ _).trans ?_
                        gcongr
                        exact (hl rb.1 σ₂ hK).2
                    _ = _ := by push_cast; ring
              _ ≤ ((rg.2.1 + C.branch : ℕ) : ℝ≥0∞) + (Tb + Tl) := by
                  refine (wp_add_const_le _ _).trans ?_
                  gcongr
                  rw [wp_add]
                  exact add_le_add hbt (wp_const_le _)
              _ = _ := by push_cast; ring
      _ ≤ Tg + (C.branch + (Tb + Tl)) := by
          rw [wp_add]
          exact add_le_add hgt (wp_const_le _)
      _ = _ := by ring

/-- **Surely decreasing loops** (port of `Caliper.Triple.whileNZ_measure`). A measure `k`
on the invariant; the guard keeps it; a nonzero verdict is only possible at a positive
measure, and the body lowers it by one. The loop runs at most `k + 1` guards and `k`
bodies, and its memory grows by at most `max (Dg + Db) 0` per iteration. No potential and
no branch-price hypothesis: termination is sure, not just almost sure. -/
theorem whileNZ_measure {Inv J : ℕ → State w → σ → Prop} {Tg Tb : ℝ≥0∞} {Dg Mg Db Mb : ℤ}
    (hg : ∀ k, ProbTriple S I C (Inv k) g (J k) Tg Dg Mg)
    (hpos : ∀ k s st, J k s st → s.regs r ≠ 0 → ∃ k', k = k' + 1)
    (hb : ∀ k, ProbTriple S I C (fun s st => J (k + 1) s st ∧ s.regs r ≠ 0) body (Inv k)
      Tb Db Mb) :
    ∀ k : ℕ, ProbTriple S I C (Inv k) (.whileNZ g r body)
      (fun s st => ∃ k', J k' s st ∧ s.regs r = 0)
      ((k + 1) * (Tg + C.branch) + k * Tb)
      (Dg + k * max (Dg + Db) 0)
      (max Mg (Dg + Mb) + k * max (Dg + Db) 0) := by
  intro k
  induction k with
  | zero =>
    have hb0 : ProbTriple S I C (fun s st => J 0 s st ∧ s.regs r ≠ 0) body
        (fun _ _ => False) 0 0 Mb := fun s st h => by
      obtain ⟨k', hk'⟩ := hpos 0 s st h.1 h.2
      omega
    have hl0 : ProbTriple S I C (fun _ _ => False) (.whileNZ g r body)
        (fun s st => ∃ k', J k' s st ∧ s.regs r = 0) 0 0 Mb := fun _ _ h => h.elim
    refine (whileNZ_unfold (hg 0) (fun s st hJ hz => ⟨0, hJ, hz⟩) hb0 hl0).conseq
      (fun _ _ h => h) (fun _ _ h => h) ?_ ?_ ?_
    · simp
    · simp
    · simp
  | succ k ih =>
    refine (whileNZ_unfold (hg (k + 1)) (fun s st hJ hz => ⟨k + 1, hJ, hz⟩) (hb k) ih).conseq
      (fun _ _ h => h) (fun _ _ h => h) ?_ ?_ ?_
    · push_cast; ring_nf; exact le_rfl
    · have hm := le_max_left (Dg + Db) 0
      have hk : (0 : ℤ) ≤ (k : ℤ) * max (Dg + Db) 0 :=
        mul_nonneg (Int.natCast_nonneg k) (le_max_right _ _)
      have hm0 := le_max_right (Dg + Db) 0
      push_cast
      rw [add_mul, one_mul]
      simp only [max_le_iff]
      constructor <;> linarith
    · have hm := le_max_left (Dg + Db) 0
      have hk : (0 : ℤ) ≤ (k : ℤ) * max (Dg + Db) 0 :=
        mul_nonneg (Int.natCast_nonneg k) (le_max_right _ _)
      have hm0 := le_max_right (Dg + Db) 0
      have hA := le_max_left Mg (Dg + Mb)
      have hB := le_max_right Mg (Dg + Mb)
      push_cast
      rw [add_mul, one_mul, ← max_add_add_left]
      simp only [max_le_iff]
      refine ⟨by linarith, by linarith, by linarith⟩

/-- **Geometric loops** (constant success probability, a corollary of the Park rule).
If each guard run stops the loop with probability at least `q` (its nonzero-verdict mass
is at most `1 - q`) and an iteration costs at most `Tg + C.branch + Tb` in expectation,
the loop terminates almost surely in expected time at most `(Tg + C.branch + Tb) / q`.
The constant potential is that bound. -/
theorem whileNZ_geom (hbr : 1 ≤ C.branch) {Inv J : State w → σ → Prop} {q Tg Tb : ℝ≥0∞}
    {Dg Mg Db Mb : ℤ} (hq : q ≠ 0) (hq1 : q ≤ 1) (hTg : Tg ≠ ⊤) (hTb : Tb ≠ ⊤)
    (hg : ProbTriple S I C Inv g J Tg Dg Mg)
    (hstop : ∀ s st, Inv s st → wp S I C g s st (fun r' _ => ind (r'.1.regs r ≠ 0)) ≤ 1 - q)
    (hb : ProbTriple S I C (fun s st => J s st ∧ s.regs r ≠ 0) body Inv Tb Db Mb)
    (hmem : Dg + Db ≤ 0) :
    ProbTriple S I C Inv (.whileNZ g r body) (fun s st => J s st ∧ s.regs r = 0)
      ((Tg + C.branch + Tb) / q) Dg (max Mg (Dg + Mb)) := by
  classical
  set A : ℝ≥0∞ := Tg + C.branch + Tb with hA
  set V : ℝ≥0∞ := A / q with hV
  have hAt : A ≠ ⊤ := by simp [A, hTg, hTb]
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hVq : V * q = A := ENNReal.div_mul_cancel hq hqt
  have hsplit : V = V * q + V * (1 - q) := by
    rw [← mul_add, add_tsub_cancel_of_le hq1, mul_one]
  have hg' : ProbTripleE S I C Inv g J (fun _ _ => V)
      (fun s _ => (C.branch : ℝ≥0∞) + if s.regs r = 0 then 0 else Tb + V) Dg Mg := by
    intro s st hs
    obtain ⟨hgm, hgt⟩ := hg s st hs
    refine ⟨hgm, ?_⟩
    have hite : ∀ r' : Outcome w, (if r'.1.regs r = 0 then (0 : ℝ≥0∞) else Tb + V) =
        (Tb + V) * ind (r'.1.regs r ≠ 0) := by
      intro r'
      by_cases hz : r'.1.regs r = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), ind_false (not_not.mpr hz), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hz), ind_true hz, mul_one]
    calc wp S I C g s st (fun r' σ' => (r'.2.1 : ℝ≥0∞) +
            ((C.branch : ℝ≥0∞) + if r'.1.regs r = 0 then 0 else Tb + V))
        = wp S I C g s st (fun r' _ => (r'.2.1 : ℝ≥0∞)) +
            (wp S I C g s st (fun _ _ => (C.branch : ℝ≥0∞)) +
              (Tb + V) * wp S I C g s st (fun r' _ => ind (r'.1.regs r ≠ 0))) := by
          rw [wp_add, wp_add, ← wp_const_mul]
          simp only [hite]
      _ ≤ Tg + (C.branch + (Tb + V) * (1 - q)) := by
          gcongr
          · exact wp_const_le _
          · exact hstop s st hs
      _ ≤ Tg + C.branch + Tb + V * (1 - q) := by
          rw [add_mul, ← add_assoc, ← add_assoc]
          gcongr
          exact mul_le_of_le_one_right zero_le tsub_le_self
      _ = V := by rw [← hA, ← hVq, ← hsplit]
  have h := ProbTripleE.whileNZ hbr (fun _ _ => V) (fun _ _ => V) (fun _ _ => Tb + V)
    (fun _ _ => 0) hg' (ProbTripleE.of_probTriple hb V) (fun _ _ _ => le_rfl)
    (fun _ _ _ => ENNReal.div_ne_top hAt hq) hmem
  exact ProbTripleE.iff_probTriple.mp h

end ProbTriple

end Caliper.Oracle
