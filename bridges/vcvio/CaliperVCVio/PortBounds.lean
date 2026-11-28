import CaliperVCVio.Bounds

/-!
# Per-port query bounds from exact counts

VCVio's security theorems take per-oracle query budgets (`IsQueryBoundP`, e.g. Fiat–Shamir's
`signHashQueryBound oa qS qH`). Every call costs exactly `1` (D1), so there are no per-port
prices: the clock only gives the total bound `B` for every port (`denote_isQueryBoundP_clock`).
**Tight** per-port budgets come from Caliper's exact call counts (`queries o τ`,
`Caliper/Count.lean`): if every partial run (`Reaches`) and every complete run (`Exec`) of `c`
from `s` makes at most `K` calls to port `o`, then **every path** of the denotation, successful
or failing, makes at most `K` calls to `o` (`denote_isQueryBoundP_port`). The hypotheses are
statements about the program alone (no implementation), so a Caliper proof discharges them once
for all oracle worlds.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

/-- The trivial per-port bound: the clock bounds the calls to every port. -/
theorem denote_isQueryBoundP_clock (p : S.Q w → Prop) [DecidablePred p] (n B : ℕ)
    (c : Stmt ι w) (s : State w) : IsQueryBoundP (denote S C n B c s).run p B := by
  rw [isQueryBoundP_iff_isChargeBound]
  have h := (isTotalQueryBound_iff_isChargeBound _ _).1 (denote_isTotalQueryBound (S := S)
    (C := C) n B c s)
  exact h.mono_charge fun q => by split <;> simp

section port
variable [DecidableEq ι] (o : ι)

/-- The predicate of calls to port `o`, on VCVio queries. -/
abbrev atPort (q : S.Q w) : Prop := q.1 = o

theorem queries_singleton (q : Query ι w) : queries o [q] = if q.o = o then 1 else 0 := by
  simp [queries_cons]

theorem leaf_cpsP {γ : Type} {B cost : ℕ} {s s' : State w} {d p : ℤ} {c₀ : Stmt ι w}
    (he : Exec S C c₀ s [] s' cost d p)
    (k : Option (Res ι w) → OracleComp (S.toSpec w) γ) (N K : ℕ) (hKN : K ≤ N)
    (hnone : IsQueryBoundP (k none) (atPort o) (N - K))
    (hsome : ∀ τ r, Exec S C c₀ s τ r.1 r.2.1 r.2.2.1 r.2.2.2 →
      IsQueryBoundP (k (some (τ, r))) (atPort o) (N - queries o τ)) :
    IsQueryBoundP ((tick S B cost s' d p).run >>= k) (atPort o) N := by
  show IsQueryBoundP (pure _ >>= k) _ N
  rw [pure_bind]
  split
  · simpa using hsome [] (s', cost, d, p) he
  · exact hnone.mono (by omega)

theorem stop_cpsP {γ : Type} (k : Option (Res ι w) → OracleComp (S.toSpec w) γ) (N K : ℕ)
    (hnone : IsQueryBoundP (k none) (atPort o) (N - K)) :
    IsQueryBoundP ((stop S : Den S w (Res ι w)).run >>= k) (atPort o) N := by
  show IsQueryBoundP (pure none >>= k) _ N
  rw [pure_bind]
  exact hnone.mono (by omega)

/-- **The count invariant**, continuation-passing: a successful run with transcript `τ` made
exactly `queries o τ` calls to `o`, and a failing path at most `K`, where `K` bounds the calls
to `o` of every partial and complete run. -/
theorem denote_cpsP {γ : Type} : ∀ (n B : ℕ) (c : Stmt ι w) (s : State w)
    (k : Option (Res ι w) → OracleComp (S.toSpec w) γ) (N K : ℕ), K ≤ N →
    (∀ τ m, Reaches S C c s τ m → queries o τ ≤ K) →
    (∀ τ s' t d p, Exec S C c s τ s' t d p → queries o τ ≤ K) →
    IsQueryBoundP (k none) (atPort o) (N - K) →
    (∀ τ r, Exec S C c s τ r.1 r.2.1 r.2.2.1 r.2.2.2 →
      IsQueryBoundP (k (some (τ, r))) (atPort o) (N - queries o τ)) →
    IsQueryBoundP ((denote S C n B c s).run >>= k) (atPort o) N := by
  intro n
  induction n with
  | zero => intro B c s k N K _ _ _ hnone _; exact stop_cpsP o k N K hnone
  | succ f ih =>
    intro B c s k N K hKN hR hE hnone hsome
    cases c with
    | skip =>
      show IsQueryBoundP (pure _ >>= k) _ N
      rw [pure_bind]
      simpa using hsome [] (s, 0, 0, 0) .skip
    | imm => exact leaf_cpsP o .imm k N K hKN hnone hsome
    | mov => exact leaf_cpsP o .mov k N K hKN hnone hsome
    | un => exact leaf_cpsP o .un k N K hKN hnone hsome
    | bin => exact leaf_cpsP o .bin k N K hKN hnone hsome
    | memAlloc => exact leaf_cpsP o .memAlloc k N K hKN hnone hsome
    | memAllocI => exact leaf_cpsP o .memAllocI k N K hKN hnone hsome
    | memFree => exact leaf_cpsP o .memFree k N K hKN hnone hsome
    | memLen => exact leaf_cpsP o .memLen k N K hKN hnone hsome
    | memPop => exact leaf_cpsP o .memPop k N K hKN hnone hsome
    | memLoad d b i =>
      show IsQueryBoundP ((if h : _ then _ else _ : Den S w (Res ι w)).run >>= k) _ N
      split
      · rename_i h; exact leaf_cpsP o (.memLoad h) k N K hKN hnone hsome
      · exact stop_cpsP o k N K hnone
    | memStore b i src =>
      show IsQueryBoundP ((if h : _ then _ else _ : Den S w (Res ι w)).run >>= k) _ N
      split
      · rename_i h; exact leaf_cpsP o (.memStore h) k N K hKN hnone hsome
      · exact stop_cpsP o k N K hnone
    | memPush b src =>
      show IsQueryBoundP ((if _ then _ else _ : Den S w (Res ι w)).run >>= k) _ N
      split
      · rename_i h; exact leaf_cpsP o (.memPush h) k N K hKN hnone hsome
      · exact stop_cpsP o k N K hnone
    | query o' dsts args =>
      rw [denote_query]
      split
      · rename_i h
        simp only [ask, OptionT.run_map, OptionT.run_lift, map_bind, map_pure, bind_assoc,
          pure_bind]
        have hK : o' = o → 1 ≤ K := fun ho => by
          have := hE _ _ _ _ _ (Exec.query (S := S) (C := C) (s := s)
            (ans := List.replicate (S.cod o') 0) h.1 h.2.1 h.2.2.1 (by simp))
          rw [queries_singleton] at this
          simpa [ho] using this
        refine (isQueryBoundP_query_bind_iff (p := atPort o) _ _ _).mpr ⟨?_, fun u => ?_⟩
        · by_cases ho : o' = o
          · exact Or.inr (by have := hK ho; omega)
          · exact Or.inl ho
        · have hs := hsome _ (s.setRegs dsts u.toList, 1, 0, 0)
            (Exec.query (S := S) (C := C) (s := s) h.1 h.2.1 h.2.2.1 u.2)
          rw [queries_singleton] at hs
          show IsQueryBoundP (k (some _)) (atPort o) _
          by_cases ho : o' = o
          · simpa [atPort, ho] using hs
          · simpa [atPort, ho] using hs
      · exact stop_cpsP o k N K hnone
    | seq c₁ c₂ =>
      simp only [denote, denoteWith, OptionT.run_bind, Option.elimM, bind_assoc]
      refine ih B c₁ s _ N K hKN (fun τ m hm => hR τ m (.seq_left hm))
        (fun τ s' t d p he => by
          have := hR _ _ (Reaches.seq_right (c₂ := c₂) he Reaches.start)
          simpa using this)
        (by simpa using hnone) ?_
      rintro τ₁ ⟨s₁, t₁, d₁, p₁⟩ e₁
      simp only [Option.elim, bind_assoc] at e₁ ⊢
      have hq₁ : queries o τ₁ ≤ K := by
        simpa using hR _ _ (Reaches.seq_right (c₂ := c₂) e₁ Reaches.start)
      refine ih (B - t₁) c₂ s₁ _ (N - queries o τ₁) (K - queries o τ₁) (by omega)
        (fun τ m hm => by
          have := hR _ _ (Reaches.seq_right e₁ hm)
          rw [queries_append] at this; omega)
        (fun τ s' t d p he => by
          have := hE _ _ _ _ _ (Exec.seq e₁ he)
          rw [queries_append] at this; omega) ?_ ?_
      · simpa [show N - queries o τ₁ - (K - queries o τ₁) = N - K by omega] using hnone
      · rintro τ₂ ⟨s₂, t₂, d₂, p₂⟩ e₂
        have := hsome (τ₁ ++ τ₂) (s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂)) (Exec.seq e₁ e₂)
        rw [queries_append] at this
        simpa [show N - queries o τ₁ - queries o τ₂ = N - (queries o τ₁ + queries o τ₂) by omega]
          using this
    | ifNZ r thn els =>
      show IsQueryBoundP ((if _ then _ else _ : Den S w (Res ι w)).run >>= k) _ N
      split
      · simp only [OptionT.run_bind, Option.elimM, bind_assoc]
        by_cases hz : s.regs r = 0
        · simp only [hz, ↓reduceIte]
          refine ih _ els s _ N K hKN (fun τ m hm => hR τ m (.ifNZ_false hz hm))
            (fun τ s' t d p he => hE _ _ _ _ _ (.ifNZ_false hz he)) (by simpa using hnone) ?_
          rintro τ ⟨s', t, d, p⟩ he
          simpa using hsome τ (s', C.branch + t, d, p) (.ifNZ_false hz he)
        · simp only [hz, ↓reduceIte]
          refine ih _ thn s _ N K hKN (fun τ m hm => hR τ m (.ifNZ_true hz hm))
            (fun τ s' t d p he => hE _ _ _ _ _ (.ifNZ_true hz he)) (by simpa using hnone) ?_
          rintro τ ⟨s', t, d, p⟩ he
          simpa using hsome τ (s', C.branch + t, d, p) (.ifNZ_true hz he)
      · exact stop_cpsP o k N K hnone
    | whileNZ g cc b =>
      simp only [denote, denoteWith, OptionT.run_bind, Option.elimM, bind_assoc]
      refine ih B g s _ N K hKN (fun τ m hm => hR τ m (.while_guard hm))
        (fun τ s' t d p he => by
          by_cases hz : s'.regs cc = 0
          · exact hE _ _ _ _ _ (.while_done he hz)
          · simpa using hR _ _ (Reaches.while_body (body := b) he hz Reaches.start))
        (by simpa using hnone) ?_
      rintro τg ⟨s₁, tg, dg, pg⟩ eg
      simp only [Option.elim] at eg ⊢
      have hqg : queries o τg ≤ K := by
        by_cases hz : s₁.regs cc = 0
        · exact hE _ _ _ _ _ (.while_done eg hz)
        · simpa using hR _ _ (Reaches.while_body (body := b) eg hz Reaches.start)
      split
      · split
        · rename_i hz
          simpa using hsome τg (s₁, tg + C.branch, dg, pg) (.while_done eg hz)
        · rename_i hz
          simp only [OptionT.run_bind, Option.elimM, bind_assoc]
          refine ih _ b s₁ _ (N - queries o τg) (K - queries o τg) (by omega)
            (fun τ m hm => by
              have := hR _ _ (Reaches.while_body eg hz hm)
              rw [queries_append] at this; omega)
            (fun τ s' t d p he => by
              have := hR _ _ (Reaches.while_loop eg hz he Reaches.start)
              simp only [List.append_nil, queries_append] at this; omega)
            (by simpa [show N - queries o τg - (K - queries o τg) = N - K by omega] using hnone)
            ?_
          rintro τb ⟨s₂, tb, db, pb⟩ eb
          simp only [Option.elim, bind_assoc] at eb ⊢
          have hqb : queries o τg + queries o τb ≤ K := by
            have := hR _ _ (Reaches.while_loop eg hz eb Reaches.start)
            simpa using this
          refine ih _ _ s₂ _ (N - queries o τg - queries o τb) (K - queries o τg - queries o τb)
            (by omega)
            (fun τ m hm => by
              have := hR _ _ (Reaches.while_loop eg hz eb hm)
              simp only [queries_append] at this; omega)
            (fun τ s' t d p he => by
              have := hE _ _ _ _ _ (Exec.while_step eg hz eb he)
              simp only [queries_append] at this; omega)
            (by simpa [show N - queries o τg - queries o τb - (K - queries o τg - queries o τb) =
              N - K by omega] using hnone) ?_
          rintro τl ⟨s₃, tl, dl, pl⟩ el
          have := hsome (τg ++ τb ++ τl) (s₃, tg + C.branch + tb + tl, dg + db + dl,
            max pg (dg + max pb (db + pl))) (Exec.while_step eg hz eb el)
          simp only [queries_append] at this
          simpa [show N - queries o τg - queries o τb - queries o τl =
            N - (queries o τg + queries o τb + queries o τl) by omega] using this
      · exact stop_cpsP o k (N - queries o τg) (K - queries o τg)
          (by simpa [show N - queries o τg - (K - queries o τg) = N - K by omega] using hnone)

/-- **Tight per-port query bound from exact counts.** If every partial run (`Reaches`) and every
complete run (`Exec`) of `c` from `s` makes at most `K` calls to port `o` (Caliper's
`queries o τ`), then every path of the denotation makes at most `K` calls to `o`: the shape of
VCVio's per-oracle budgets (`IsQueryBoundP (·.1 = o) K`). Holds at every fuel and clock. -/
theorem denote_isQueryBoundP_port (K : ℕ) (n B : ℕ) (c : Stmt ι w) (s : State w)
    (hR : ∀ τ m, Reaches S C c s τ m → queries o τ ≤ K)
    (hE : ∀ τ s' t d p, Exec S C c s τ s' t d p → queries o τ ≤ K) :
    IsQueryBoundP (denote S C n B c s).run (atPort o) K := by
  simpa using denote_cpsP (S := S) (C := C) o n B c s pure K K le_rfl hR hE trivial
    (fun _ _ _ => trivial)

end port

end CaliperVCVio
