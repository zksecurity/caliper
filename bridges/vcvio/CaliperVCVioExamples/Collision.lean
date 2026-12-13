import CaliperVCVioExamples.RandomOracle
import VCVio.OracleComp.QueryTracking.Birthday

/-!
# Finding a collision in the random oracle is hard, from time alone

For **any** Caliper program `A : Stmt Unit w` whose only oracle is VCVio's random oracle
(`roImpl`, see `RandomOracle`), from any initial state `s`, under any cost model, the
probability that it finds a collision is bounded by its running time. No bound on its number of
oracle calls is assumed anywhere: a call costs one time unit, so the time bounds the calls.

Scope: the random oracle is the program's only oracle, so its only randomness is the oracle's
answers. Since every bound is uniform in `s`, an adversary's own coins can be supplied in `s`
(averaging over them keeps the bound); an adversary that calls a tape oracle next to the random
oracle (`Stmt (Unit ⊕ TapeOp) w`) is outside these statements, as is one with further oracles.
VCVio's `ROMCRAdversary` has the same scope. The statements are Caliper `wp`s; `prEvent_success`
turns them into VCVio `Pr` forms as in `RandomOracle.collide_prob_pr`.

* `pColl_le_sum`: the birthday induction over a computation with at most `m` calls (VCVio's
  `prEvent_cacheCollision_run_le_sum_aux`, replayed for Caliper's PMF semantics, with VCVio's
  counting lemma `card_responses_creating_cacheCollision_le` for one fresh answer).
* `clock_coll_le`: the probability that `A` finishes within time `B` *and* leaves a collision in
  the table (a joint event, not conditioned on finishing) is at most `B (B - 1) / 2^(w+1)`. The clocked denotation of `A` makes at
  most `B` calls (`denote_isTotalQueryBound`) at every fuel, and `adequacy` (the supremum over
  fuel) turns it back into Caliper's `wpT`, for every cost model.
* `coll_le_of_time`: time at most `T` on every terminating execution gives `T (T - 1) / 2^(w+1)`.
* `coll_le_of_expected`, `coll_le_of_probTriple`: time `T` summed over terminating outcomes
  (the expected running time, under a `ProbTriple`) gives `T / (B + 1) + B (B - 1) / 2^(w+1)` for
  every `B` (Markov on the clock, `wp_clockout_le`).
* All bounds are on the probability of *terminating* with the event; a run that never finishes
  contributes nothing.
* The game: `game A` runs `A`, which leaves two inputs in `(r1, r2)` and `(r3, r4)`, then hashes
  both; `Wins` is "distinct inputs, equal hashes". `wins_le_coll`: a win leaves a collision in
  the table, almost surely. `game_le_of_time`: time `T` on every terminating execution gives
  `(T + 2)(T + 1) / 2^(w+1)`, as VCVio's `romCRAdvantage_le_birthday` does for `T` queries.
  `game_le_of_probTriple`: expected time `T` gives `(T + 2) / (B + 1) + B (B - 1) / 2^(w+1)`.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVioExamples.Collision

open Caliper CaliperVCVio CaliperVCVio.Example CaliperVCVioExamples.RandomOracle

variable {w : ℕ}

/-- The number of hash values, `2^w`. -/
abbrev N (w : ℕ) : ℝ≥0∞ := ((2 ^ w : ℕ) : ℝ≥0∞)

/-- A collision in the random oracle's table: two distinct pairs with the same hash. -/
abbrev Coll (cache : (CompSpec w).QueryCache) : Prop := CacheHasCollision cache

/-- The run of a computation over the word interface against the random oracle, as a PMF. -/
noncomputable def runRO' {β : Type} (t : OracleComp ((oneOracle 2 1).toSpec w) β)
    (cache : (CompSpec w).QueryCache) : PMF (Option (β × (CompSpec w).QueryCache)) :=
  ((simulateQ (roImpl.toQueryImpl (oneOracle 2 1)) t).run cache).run

/-- The probability that the run ends with a collision in the table. -/
noncomputable def pColl {β : Type} (t : OracleComp ((oneOracle 2 1).toSpec w) β)
    (cache : (CompSpec w).QueryCache) : ℝ≥0∞ :=
  (runRO' t cache).expect fun x => x.elim 0 fun p => ind (Coll p.2)

theorem pColl_le_one {β : Type} (t : OracleComp ((oneOracle 2 1).toSpec w) β) (cache) :
    pColl t cache ≤ 1 := by
  refine le_trans (PMF.expect_mono _ fun x => ?_) (le_of_eq (PMF.expect_const _ 1))
  rcases x with _ | ⟨_, c⟩
  · exact zero_le
  · exact ind_le_one _

/-- A fresh uniform answer creates a collision with probability at most `k / 2^w`, when the
table has no collision and its keys fit in `k` (VCVio's counting lemma). -/
theorem fresh_coll_le {cache : (CompSpec w).QueryCache} (hnc : ¬Coll cache) {k : ℕ}
    {S : Finset (Word w × Word w)} (hS : S.card ≤ k) (hmem : ∀ t, cache t ≠ none → t ∈ S)
    (t : Word w × Word w) :
    ∑ u : Word w, (N w)⁻¹ * ind (Coll (cache.cacheQuery t u)) ≤ k * (N w)⁻¹ := by
  classical
  have hcard := (card_responses_creating_cacheCollision_le (t := t) hnc hmem).trans hS
  rw [← Finset.mul_sum, mul_comm]
  gcongr
  calc ∑ u : Word w, ind (Coll (cache.cacheQuery t u))
      = ((Finset.univ.filter fun u : Word w => Coll (cache.cacheQuery t u)).card : ℝ≥0∞) := by
        simp only [ind, Finset.sum_boole]
    _ ≤ k := by exact_mod_cast hcard

/-- One call, then the continuation. -/
theorem runRO'_query_bind {β : Type} (q : (oneOracle 2 1).Q w)
    (k : ((oneOracle 2 1).toSpec w).Range q → OracleComp ((oneOracle 2 1).toSpec w) β) (cache) :
    runRO' (liftM (((oneOracle 2 1).toSpec w).query q) >>= k) cache =
      ((roImpl () q.2.toList cache).map (shapeAns ((oneOracle 2 1).cod q.1))).bind fun o =>
        o.elim (PMF.pure none) fun p => runRO' (k p.1) p.2 := by
  unfold runRO'
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind, Option.elimM]
  rfl

theorem pColl_query_bind {β : Type} (q : (oneOracle 2 1).Q w)
    (k : ((oneOracle 2 1).toSpec w).Range q → OracleComp ((oneOracle 2 1).toSpec w) β) (cache) :
    pColl (liftM (((oneOracle 2 1).toSpec w).query q) >>= k) cache =
      (roImpl () q.2.toList cache).expect fun z =>
        (shapeAns ((oneOracle 2 1).cod q.1) z).elim 0 fun p => pColl (k p.1) p.2 := by
  unfold pColl
  rw [runRO'_query_bind, PMF.expect_bind, PMF.expect_map]
  congr 1; funext z
  rcases shapeAns ((oneOracle 2 1).cod q.1) z with _ | p
  · simp
  · rfl

/-- **The birthday induction**, over any computation on the word interface that makes at
most `m` calls: from a collision-free table whose keys fit in `k`, the run ends with a collision
with probability at most `∑ j < m, (k + j) / 2^w`. This is VCVio's
`prEvent_cacheCollision_run_le_sum_aux`, replayed for Caliper's PMF semantics. -/
theorem pColl_le_sum {β : Type} (t : OracleComp ((oneOracle 2 1).toSpec w) β) :
    ∀ (m k : ℕ) (cache : (CompSpec w).QueryCache), IsTotalQueryBound t m → ¬Coll cache →
      (∃ S : Finset (Word w × Word w), S.card ≤ k ∧ ∀ x, cache x ≠ none → x ∈ S) →
      pColl t cache ≤ ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ≥0∞) * (N w)⁻¹ := by
  classical
  induction t using OracleComp.inductionOn with
  | pure x =>
    intro m k cache _ hnc _
    change (PMF.pure (some (x, cache))).expect _ ≤ _
    simp [ind_false hnc]
  | query_bind q kont ih =>
    intro m k cache hm hnc hS
    rw [isTotalQueryBound_query_bind_iff] at hm
    obtain ⟨hpos, hrest⟩ := hm
    rw [pColl_query_bind]
    obtain ⟨⟨⟩, ⟨l, hl⟩⟩ := q
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [oneOracle] at hl
    · simp [oneOracle] at hl
    swap
    · simp [oneOracle] at hl
    change (roImpl () [a, b] cache).expect _ ≤ _
    rw [roImpl_apply]
    obtain ⟨S, hSk, hSmem⟩ := hS
    cases hc : cache (a, b) with
    | some u =>
      simp only [PMF.expect_pure, shapeAns, List.length_singleton]
      rw [dite_eq_left_of_eq_true (eq_true (show 1 = (oneOracle 2 1).cod () from rfl))]
      exact (ih _ (m - 1) k cache (hrest _) hnc ⟨S, hSk, hSmem⟩).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le m 1)))
    | none =>
      simp only [PMF.expect_map, expect_uniformPMF, shapeAns, List.length_singleton]
      simp only [dite_eq_left_of_eq_true (eq_true (show 1 = (oneOracle 2 1).cod () from rfl)), Option.elim]
      set R := ∑ j ∈ Finset.range (m - 1), ((k + 1 + j : ℕ) : ℝ≥0∞) * (N w)⁻¹
      -- each answer: a new collision (at most `1`), or the induction at `k + 1`
      have hv : ∀ v : Word w, pColl (kont ⟨[v], rfl⟩) (cache.cacheQuery (a, b) v) ≤
          ind (Coll (cache.cacheQuery (a, b) v)) + R := by
        intro v
        by_cases hcv : Coll (cache.cacheQuery (a, b) v)
        · rw [ind_true hcv]
          exact (pColl_le_one _ _).trans le_self_add
        · rw [ind_false hcv, zero_add]
          refine ih _ (m - 1) (k + 1) _ (hrest _) hcv ⟨insert (a, b) S,
            (Finset.card_insert_le _ _).trans (by omega), fun x hx => ?_⟩
          by_cases hx' : x = (a, b)
          · exact hx' ▸ Finset.mem_insert_self _ _
          · rw [QueryCache.cacheQuery_of_ne _ _ hx'] at hx
            exact Finset.mem_insert_of_mem (hSmem x hx)
      calc ∑ v : Word w, (N w)⁻¹ * pColl (kont ⟨[v], rfl⟩) (cache.cacheQuery (a, b) v)
          ≤ ∑ v : Word w, ((N w)⁻¹ * ind (Coll (cache.cacheQuery (a, b) v)) + (N w)⁻¹ * R) :=
            Finset.sum_le_sum fun v _ => by rw [← mul_add]; gcongr; exact hv v
        _ = ∑ v : Word w, (N w)⁻¹ * ind (Coll (cache.cacheQuery (a, b) v)) + R := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Word.sum_uniform, one_mul]
        _ ≤ (k : ℝ≥0∞) * (N w)⁻¹ + R := by
            gcongr; exact fresh_coll_le hnc hSk hSmem (a, b)
        _ = ∑ j ∈ Finset.range m, ((k + j : ℕ) : ℝ≥0∞) * (N w)⁻¹ := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [Finset.sum_range_succ', add_comm]
            simp only [R, Nat.add_sub_cancel, add_zero]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show k + 1 + j = k + (j + 1) by omega]

/-! ## From the time budget to a collision bound -/

/-- The empty table has no collision. -/
theorem not_coll_empty : ¬Coll (∅ : (CompSpec w).QueryCache) := by
  rintro ⟨t₁, -, u₁, -, -, h₁, -⟩
  simp at h₁

/-- **The birthday bound on the clock.** For **any** Caliper program `A` over the random
oracle alone, from any state, under any cost model, the probability of *finishing within time `B` with a collision in the table* (a joint
event, not a probability conditioned on finishing) is at most `B (B - 1) / 2^(w+1)`. No query bound is assumed: each call costs one
time unit, so the clock bounds the calls. -/
theorem clock_coll_le (C : CostModel) (A : Stmt Unit w) (s : State w)
    (B : ℕ) :
    wpT (oneOracle 2 1) roImpl C A s ∅ (fun _ r σ' => ind (r.2.1 ≤ B) * ind (Coll σ')) ≤
      ((B * (B - 1) : ℕ) : ℝ≥0∞) / (2 * N w) := by
  classical
  rw [adequacy roImpl B A s ∅ (fun _ _ σ' => ind (Coll σ'))]
  refine iSup_le fun n => ?_
  calc denoteLaw (oneOracle 2 1) C roImpl n B A s ∅ (fun _ _ σ' => ind (Coll σ'))
      ≤ pColl (denote (oneOracle 2 1) C n B A s).run ∅ := by
        unfold denoteLaw pColl PMF.expect
        refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
        rcases x with _ | ⟨_ | ⟨τ, r⟩, σ'⟩
        · exact le_rfl
        · exact zero_le
        · exact le_rfl
    _ ≤ ∑ j ∈ Finset.range B, ((0 + j : ℕ) : ℝ≥0∞) * (N w)⁻¹ :=
        pColl_le_sum _ B 0 ∅ (denote_isTotalQueryBound _ B A s) not_coll_empty
          ⟨∅, le_rfl, fun x hx => absurd rfl hx⟩
    _ = ((B * (B - 1) : ℕ) : ℝ≥0∞) / (2 * N w) := by
        simp only [zero_add]
        exact ENNReal.gauss_sum_inv_eq B (N w)

/-- **Worst-case time.** If every terminating execution of `A` takes time at most `T` (whatever
the oracle answers), the probability of terminating with a collision in the table is at most
`T (T - 1) / 2^(w+1)`. Runs that never finish contribute nothing to either side. -/
theorem coll_le_of_time (C : CostModel) (A : Stmt Unit w) (s : State w)
    (T : ℕ) (hT : ∀ τ s' t d p, Exec (oneOracle 2 1) C A s τ s' t d p → t ≤ T) :
    wp (oneOracle 2 1) roImpl C A s ∅ (fun _ σ' => ind (Coll σ')) ≤
      ((T * (T - 1) : ℕ) : ℝ≥0∞) / (2 * N w) := by
  refine le_of_eq_of_le (wpT_congr fun τ r σ' he => ?_) (clock_coll_le C A s T)
  show ind (Coll σ') = ind (r.2.1 ≤ T) * ind (Coll σ')
  rw [ind_true (hT _ _ _ _ _ he), one_mul]

/-- **Expected time.** For any `A` and every clock `B`, the probability of terminating with a
collision in the table is at most `W / (B + 1) + B (B - 1) / 2^(w+1)`, where `W` is the time
summed over terminating outcomes (`wp` of the time). Nothing about the number of calls, or
about the worst case, is assumed. Under a `ProbTriple` (almost-sure termination) `W` is the
ordinary expected running time (`coll_le_of_probTriple`). -/
theorem coll_le_of_expected (C : CostModel) (A : Stmt Unit w)
    (s : State w) (B : ℕ) :
    wp (oneOracle 2 1) roImpl C A s ∅ (fun _ σ' => ind (Coll σ')) ≤
      ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * wp (oneOracle 2 1) roImpl C A s ∅ (fun r _ => (r.2.1 : ℝ≥0∞)) +
        ((B * (B - 1) : ℕ) : ℝ≥0∞) / (2 * N w) := by
  calc wp (oneOracle 2 1) roImpl C A s ∅ (fun _ σ' => ind (Coll σ'))
      ≤ wp (oneOracle 2 1) roImpl C A s ∅ (fun r σ' =>
          ind (B < r.2.1) + ind (r.2.1 ≤ B) * ind (Coll σ')) := by
        refine wpT_mono fun _ r σ' => ?_
        show ind (Coll σ') ≤ ind (B < r.2.1) + ind (r.2.1 ≤ B) * ind (Coll σ')
        by_cases h : r.2.1 ≤ B
        · rw [ind_true h, one_mul]; exact le_add_self
        · rw [ind_true (not_le.mp h)]; exact (ind_le_one _).trans le_self_add
    _ = _ := wp_add _ _
    _ ≤ _ := add_le_add (wp_clockout_le roImpl A s ∅ B) (clock_coll_le C A s B)

/-- With a `ProbTriple` for `A` (expected time `T`): collision probability at most
`T / (B + 1) + B (B - 1) / 2^(w+1)` for every `B`. -/
theorem coll_le_of_probTriple (C : CostModel) {A : Stmt Unit w}
    {P Q : State w → (CompSpec w).QueryCache → Prop} {T : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple (oneOracle 2 1) roImpl C P A Q T D M) {s : State w} (hs : P s ∅) (B : ℕ) :
    wp (oneOracle 2 1) roImpl C A s ∅ (fun _ σ' => ind (Coll σ')) ≤
      ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * T + ((B * (B - 1) : ℕ) : ℝ≥0∞) / (2 * N w) :=
  (coll_le_of_expected C A s B).trans (by gcongr; exact (hA s ∅ hs).2)

/-! ## The collision-finding game -/

/-- The game's check: hash the two claimed inputs `(r1, r2)` and `(r3, r4)` into `r5`, `r6`. -/
def check : Stmt Unit w := .seq (.query () [5] [1, 2]) (.query () [6] [3, 4])

/-- After the check, the table holds both claimed hashes. -/
abbrev Checked (s : State w) (cache : (CompSpec w).QueryCache) : Prop :=
  cache (s.regs 1, s.regs 2) = some (s.regs 5) ∧ cache (s.regs 3, s.regs 4) = some (s.regs 6)

theorem check_spec (C : CostModel) :
    ProbTriple (oneOracle 2 1) roImpl C (fun _ _ => True) (check (w := w)) Checked 2 0 0 := by
  have h₁ := ro_query (w := w) C (d := 5) (x := 1) (y := 2) (P := fun _ _ => True)
    (Q := fun s cache => cache (s.regs 1, s.regs 2) = some (s.regs 5))
    fun s _ _ u _ hu _ => by convert hu using 2 <;> simp
  have h₂ := ro_query (w := w) C (d := 6) (x := 3) (y := 4)
    (P := fun s cache => cache (s.regs 1, s.regs 2) = some (s.regs 5)) (Q := Checked)
    fun s _ hP u _ hu hmono => ⟨by convert hmono _ _ hP using 2 <;> simp,
      by convert hu using 2 <;> simp⟩
  refine (h₁.seq h₂).conseq (fun _ _ h => h) (fun _ _ h => h) ?_ (by simp) (by simp)
  norm_num

/-- **The collision-finding game**: run the adversary `A`, which leaves two inputs in
`(r1, r2)` and `(r3, r4)`, then hash both. -/
def game (A : Stmt Unit w) : Stmt Unit w := .seq A check

/-- The adversary wins: two distinct inputs with the same hash. -/
abbrev Wins (s : State w) : Prop := (s.regs 1, s.regs 2) ≠ (s.regs 3, s.regs 4) ∧ s.regs 5 = s.regs 6

/-- A win leaves a collision in the table, almost surely. -/
theorem wins_le_coll (C : CostModel) (A : Stmt Unit w) (s : State w) :
    wp (oneOracle 2 1) roImpl C (game A) s ∅ (fun r _ => ind (Wins r.1)) ≤
      wp (oneOracle 2 1) roImpl C (game A) s ∅ (fun _ σ' => ind (Coll σ')) := by
  classical
  rw [wp, wp, game, wpT_seq, wpT_seq]
  refine wpT_mono fun _ r₁ σ₁ => ?_
  -- the check, from every state: off a null set, a win is a collision
  have hmass := (check_spec (w := w) C r₁.1 σ₁ trivial).1
  have hbad := wp_ind_compl_eq_zero hmass
  have hle : ∀ (r : Outcome w) (σ' : (CompSpec w).QueryCache), ind (Wins r.1) ≤
      ind (Coll σ') + ind (¬ (Checked r.1 σ' ∧ r.2.2.1 ≤ 0 ∧ r.2.2.2 ≤ 0)) := by
    intro r σ'
    by_cases hc : Checked r.1 σ' ∧ r.2.2.1 ≤ 0 ∧ r.2.2.2 ≤ 0
    · by_cases hw : Wins r.1
      · rw [ind_true hw, ind_true ?_]; · exact le_self_add
        obtain ⟨⟨h₁, h₂⟩, -⟩ := hc
        exact ⟨_, _, _, _, hw.1, h₁, h₂, heq_of_eq hw.2⟩
      · rw [ind_false hw]; exact zero_le
    · rw [ind_true hc]; exact (ind_le_one _).trans le_add_self
  calc wpT (oneOracle 2 1) roImpl C check r₁.1 σ₁ (fun _ r₂ σ₂ => ind (Wins (seqOut r₁ r₂).1))
      ≤ wp (oneOracle 2 1) roImpl C check r₁.1 σ₁ (fun r σ' =>
          ind (Coll σ') + ind (¬ (Checked r.1 σ' ∧ r.2.2.1 ≤ 0 ∧ r.2.2.2 ≤ 0))) :=
        wpT_mono fun _ r σ' => hle r σ'
    _ = _ := by rw [wp_add, hbad, add_zero]

/-- **Worst-case version.** If every terminating execution of `A` takes time at most `T`, it
terminates having found a collision
with probability at most `(T + 2)(T + 1) / 2^(w+1)`: no bound on its oracle calls is assumed. -/
theorem game_le_of_time (C : CostModel) (A : Stmt Unit w) (s : State w)
    (T : ℕ) (hT : ∀ τ s' t d p, Exec (oneOracle 2 1) C A s τ s' t d p → t ≤ T) :
    wp (oneOracle 2 1) roImpl C (game A) s ∅ (fun r _ => ind (Wins r.1)) ≤
      (((T + 2) * (T + 1) : ℕ) : ℝ≥0∞) / (2 * N w) := by
  refine (wins_le_coll C A s).trans (coll_le_of_time C _ s (T + 2) ?_)
  intro τ s' t d p he
  cases he with
  | seq h₁ h₂ =>
    have hc := h₂.straight_time_eq (show (check (w := w)).Straight from ⟨trivial, trivial⟩)
    have := hT _ _ _ _ _ h₁
    simp only [check, Stmt.staticTime] at hc
    omega

/-- **Expected-time version.** If `A` has a `ProbTriple` with expected time `T`, it finds a
collision with probability at most `(T + 2) / (B + 1) + B (B - 1) / 2^(w+1)`, for every `B`. -/
theorem game_le_of_probTriple (C : CostModel) {A : Stmt Unit w}
    {P Q : State w → (CompSpec w).QueryCache → Prop} {T : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple (oneOracle 2 1) roImpl C P A Q T D M) {s : State w} (hs : P s ∅) (B : ℕ) :
    wp (oneOracle 2 1) roImpl C (game A) s ∅ (fun r _ => ind (Wins r.1)) ≤
      ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * (T + 2) + ((B * (B - 1) : ℕ) : ℝ≥0∞) / (2 * N w) := by
  have hG := (hA.conseq (Q' := fun _ _ => True) (fun _ _ h => h) (fun _ _ _ => trivial)
    le_rfl le_rfl le_rfl).seq (check_spec C)
  exact (wins_le_coll C A s).trans (coll_le_of_probTriple C hG hs B)

end CaliperVCVioExamples.Collision
