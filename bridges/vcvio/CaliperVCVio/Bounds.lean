import CaliperVCVio.Denote

/-!
# Query bounds for free

The clock makes VCVio's structural query bounds hold *by construction* of the denotation.
Every call costs exactly `1` (owner decision D1) and the clock is checked before every
instruction, so along **every** path of the clock-`B` tree, successful or failing, at most `B`
calls are made (`denote_isTotalQueryBound`). No Caliper theorem is needed and no hypothesis on
the cost table: the bound holds for every `CostModel`.

Caliper's time theorems then say how often the clock is hit: under a worst-case bound on
terminating runs, never on a terminating run, so the clock-`B` law equals Caliper's `wpT`
(`denoteLaw_eq_wpT_of_time_le`; runs that never terminate still hit the clock, with weight
`0` on both sides), and with probability at most `T/(B+1)` under an expected-time
`ProbTriple` (`ProbTriple.denote_success`). Per-port bounds are in `PortBounds.lean`.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

theorem tick_cps {γ : Type} (B cost : ℕ) (s' : State w) (d p : ℤ)
    (k : Option (Res ι w) → OracleComp (S.toSpec w) γ) (N : ℕ) (hBN : B ≤ N)
    (hnone : IsTotalQueryBound (k none) (N - B))
    (hsome : ∀ τ r, r.2.1 ≤ B → IsTotalQueryBound (k (some (τ, r))) (N - r.2.1)) :
    IsTotalQueryBound ((tick S B cost s' d p).run >>= k) N := by
  show IsTotalQueryBound (pure _ >>= k) N
  rw [pure_bind]
  split
  · rename_i h
    exact (hsome [] (s', cost, d, p) h).mono (by omega)
  · exact hnone.mono (by omega)

theorem stop_cps {γ : Type} (B : ℕ) (k : Option (Res ι w) → OracleComp (S.toSpec w) γ) (N : ℕ)
    (hBN : B ≤ N) (hnone : IsTotalQueryBound (k none) (N - B)) :
    IsTotalQueryBound ((stop S : Den S w (Res ι w)).run >>= k) N := by
  show IsTotalQueryBound (pure none >>= k) N
  rw [pure_bind]
  exact hnone.mono (by omega)

/-- **The clock invariant**, continuation-passing: a successful run of time `t` made at most
`t` calls, a failed run at most `B`. -/
theorem denote_cps {γ : Type} : ∀ (n B : ℕ) (c : Stmt ι w) (s : State w)
    (k : Option (Res ι w) → OracleComp (S.toSpec w) γ) (N : ℕ), B ≤ N →
    IsTotalQueryBound (k none) (N - B) →
    (∀ τ r, r.2.1 ≤ B → IsTotalQueryBound (k (some (τ, r))) (N - r.2.1)) →
    IsTotalQueryBound ((denote S C n B c s).run >>= k) N := by
  intro n
  induction n with
  | zero =>
    intro B c s k N hBN hnone _
    exact stop_cps B k N hBN hnone
  | succ f ih =>
    intro B c s k N hBN hnone hsome
    cases c with
    | skip =>
      show IsTotalQueryBound (pure _ >>= k) N
      rw [pure_bind]
      exact (hsome [] (s, 0, 0, 0) (Nat.zero_le _)).mono (by omega)
    | imm d v => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | mov d a => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | un op d a => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | bin op d a b => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | memAlloc b n => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | memAllocI b n => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | memFree b => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | memLen d b => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | memPop b => exact tick_cps _ _ _ _ _ k N hBN hnone hsome
    | memLoad d b i =>
      show IsTotalQueryBound ((if h : _ then _ else _ : Den S w (Res ι w)).run >>= k) N
      split
      · exact tick_cps _ _ _ _ _ k N hBN hnone hsome
      · exact stop_cps B k N hBN hnone
    | memStore b i src =>
      show IsTotalQueryBound ((if h : _ then _ else _ : Den S w (Res ι w)).run >>= k) N
      split
      · exact tick_cps _ _ _ _ _ k N hBN hnone hsome
      · exact stop_cps B k N hBN hnone
    | memPush b src =>
      show IsTotalQueryBound ((if _ then _ else _ : Den S w (Res ι w)).run >>= k) N
      split
      · exact tick_cps _ _ _ _ _ k N hBN hnone hsome
      · exact stop_cps B k N hBN hnone
    | query o dsts args =>
      rw [denote_query]
      split
      · rename_i h
        simp only [ask, OptionT.run_map, OptionT.run_lift, map_bind, map_pure, bind_assoc,
          pure_bind]
        refine isTotalQueryBound_query_bind_iff.mpr ⟨by omega, fun u => ?_⟩
        exact (hsome _ _ h.2.2.2).mono (by simp)
      · exact stop_cps B k N hBN hnone
    | seq c₁ c₂ =>
      simp only [denote, denoteWith, OptionT.run_bind, Option.elimM, bind_assoc]
      refine ih B c₁ s _ N hBN (by simpa using hnone) ?_
      rintro τ₁ ⟨s₁, t₁, d₁, p₁⟩ ht₁
      simp only [Option.elim, bind_assoc] at ht₁ ⊢
      refine ih (B - t₁) c₂ s₁ _ (N - t₁) (by omega) ?_ ?_
      · simpa [show N - t₁ - (B - t₁) = N - B by omega] using hnone
      · rintro τ₂ ⟨s₂, t₂, d₂, p₂⟩ ht₂
        simp only at ht₂
        simpa [show N - t₁ - t₂ = N - (t₁ + t₂) by omega] using
          hsome (τ₁ ++ τ₂) (s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂)) (by simp; omega)
    | ifNZ c thn els =>
      show IsTotalQueryBound ((if _ then _ else _ : Den S w (Res ι w)).run >>= k) N
      split
      · rename_i hb
        simp only [OptionT.run_bind, Option.elimM, bind_assoc]
        refine (ih (B - C.branch) _ s _ (N - C.branch) (by omega) ?_ ?_).mono (by omega)
        · simpa [show N - C.branch - (B - C.branch) = N - B by omega] using hnone
        · rintro τ ⟨s', t, d, p⟩ ht
          simp only [Option.elim] at ht ⊢
          simpa [show N - C.branch - t = N - (C.branch + t) by omega] using
            hsome τ (s', C.branch + t, d, p) (by simp; omega)
      · exact stop_cps B k N hBN hnone
    | whileNZ g cc b =>
      simp only [denote, denoteWith, OptionT.run_bind, Option.elimM, bind_assoc]
      refine ih B g s _ N hBN (by simpa using hnone) ?_
      rintro τg ⟨s₁, tg, dg, pg⟩ htg
      simp only [Option.elim] at htg ⊢
      split
      · rename_i hbr
        split
        · have := hsome τg (s₁, tg + C.branch, dg, pg) (by simp; omega)
          simp only at this
          simpa using this.mono (by omega)
        · simp only [OptionT.run_bind, Option.elimM, bind_assoc]
          refine (ih (B - tg - C.branch) b s₁ _ (N - tg - C.branch) (by omega) ?_ ?_).mono
            (by omega)
          · simpa [show N - tg - C.branch - (B - tg - C.branch) = N - B by omega] using hnone
          · rintro τb ⟨s₂, tb, db, pb⟩ htb
            simp only [Option.elim, bind_assoc] at htb ⊢
            refine ih (B - tg - C.branch - tb) _ s₂ _ (N - tg - C.branch - tb) (by omega) ?_ ?_
            · simpa [show N - tg - C.branch - tb - (B - tg - C.branch - tb) = N - B by omega]
                using hnone
            · rintro τl ⟨s₃, tl, dl, pl⟩ htl
              simp only at htl ⊢
              simpa [show N - tg - C.branch - tb - tl = N - (tg + C.branch + tb + tl) by omega]
                using hsome (τg ++ τb ++ τl) (s₃, tg + C.branch + tb + tl, dg + db + dl,
                  max pg (dg + max pb (db + pl))) (by simp; omega)
      · exact stop_cps (B - tg) k (N - tg) (by omega)
          (by simpa [show N - tg - (B - tg) = N - B by omega] using hnone)

/-- **Total query bound from the clock.** Every path of the clock-`B` denotation, successful
or failing, makes at most `B` calls. No hypothesis: a call costs exactly one unit. -/
theorem denote_isTotalQueryBound (n B : ℕ) (c : Stmt ι w) (s : State w) :
    IsTotalQueryBound (denote S C n B c s).run B := by
  simpa using denote_cps (S := S) (C := C) n B c s pure B le_rfl trivial (fun _ _ _ => trivial)

end CaliperVCVio
