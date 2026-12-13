import CaliperVCVio.Example

/-!
# A Caliper program with random-oracle access, from VCVio

The oracle is **VCVio's lazy random oracle** `randomOracle` on a 2-to-1 compression spec,
turned into a Caliper implementation by the bridge (`roImpl := compW.toImpl (liftOpt ro)`,
from `CaliperVCVio.Example`). Nothing oracle-specific is in Caliper.

1. **One call** (`roImpl_apply`): on a cache hit the Caliper implementation answers the cached
   word, on a miss a uniform word that it caches. This is VCVio's `randomOracle.run_eq`, read
   through the bridge. `roImpl_support` and the query rule `ro_query` follow.
2. **Caliper proofs.** `prog_consistent`: hashing the same pair twice gives the same word with
   probability one, in time `2`, with no memory. `collide_prob`: two distinct, uncached pairs
   collide with probability exactly `2^-w`.
3. **VCVio statements** about the same programs under the same oracle, by adequacy:
   `prog_consistent_pr` (`Pr{…}[r3 = r4] = 1`) and `collide_prob_pr` (`= 2^-w`).
4. **Reuse.** `prog_consistent_game` lifts the consistency proof into the world with a second,
   user-written oracle (a counter) by `ProbTriple.lift`, and `prog_consistent_game_vcvio`
   states it against the two-oracle VCVio handler.
5. **Runs.** Both programs run inside VCVio with real randomness; the deterministic parts of
   the results are checked with `#guard_msgs`, the collision count is printed.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVioExamples.RandomOracle

open Caliper CaliperVCVio CaliperVCVio.Example

variable {w : ℕ}

theorem roImpl_apply (a b : Word w) (cache : (CompSpec w).QueryCache) :
    roImpl () [a, b] cache =
      match cache (a, b) with
      | some u => PMF.pure (some ([u], cache))
      | none => (uniformPMF w).map fun u => some ([u], cache.cacheQuery (a, b) u) := by
  unfold roImpl WordIface.toImpl
  rw [WordIface.impl_liftOpt compW pairT compW_parse, ← ofHandler'_eq]
  unfold ofHandler'
  split
  swap
  · rename_i hx; exact absurd rfl hx
  simp only [WordIface.implT]
  erw [StateT.run_map, toPMF_map, PMF.map_comp]
  change PMF.map _ (toPMF ((ro w (a, b)).run cache)) = _
  rw [randomOracle.run_eq]
  cases h : cache (a, b) with
  | some u => rw [toPMF_pure, PMF.pure_map]; rfl
  | none =>
    rw [toPMF_bind, toPMF_uniformSample_bitVec]
    simp only [toPMF_pure]
    rw [show (fun u : Word w => PMF.pure (u, cache.cacheQuery (a, b) u)) =
        PMF.pure ∘ (fun u : Word w => (u, cache.cacheQuery (a, b) u)) from rfl,
      PMF.bind_pure_comp, PMF.map_comp]
    rfl

/-- **What one call can return.** A nonzero-weight answer is one word `u`, the new table maps
the queried pair to `u`, and every entry already in the table is kept. (So a cached pair is
answered by its cached value: both lookups agree.) -/
theorem roImpl_support {a b : Word w} {cache cache' : (CompSpec w).QueryCache}
    {ans : List (Word w)} (h : roImpl () [a, b] cache (some (ans, cache')) ≠ 0) :
    ∃ u, ans = [u] ∧ cache' (a, b) = some u ∧
      ∀ t v, cache t = some v → cache' t = some v := by
  rw [roImpl_apply] at h
  cases hc : cache (a, b) with
  | some v =>
    rw [hc] at h
    simp only [ne_eq, PMF.pure_apply, ite_eq_right_iff, Option.some.injEq, Prod.mk.injEq,
      Classical.not_imp] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    exact ⟨v, rfl, hc, fun _ _ ht => ht⟩
  | none =>
    rw [hc] at h
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr h)
    simp only [Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    refine ⟨u, rfl, QueryCache.cacheQuery_self _ _ _, fun t v ht => ?_⟩
    by_cases hta : t = (a, b)
    · subst hta; rw [hc] at ht; cases ht
    · rw [QueryCache.cacheQuery_of_ne _ _ hta]; exact ht

/-! ## The Caliper side: a program logic for the random oracle -/

/-- **The random oracle's query rule**, at any call site `d ← H(x, y)`: the answer `u` is what
the new table records for the pair, and every entry already in the table is kept. -/
theorem ro_query (C : CostModel) {d x y : Reg} {P Q : State w → (CompSpec w).QueryCache → Prop}
    (hQ : ∀ s cache, P s cache → ∀ u cache', cache' (s.regs x, s.regs y) = some u →
      (∀ t v, cache t = some v → cache' t = some v) → Q (s.setReg d u) cache') :
    ProbTriple (oneOracle 2 1) roImpl C P (.query () [d] [x, y]) Q 1 0 0 :=
  ProbTriple.query_of_lossless roImpl_lossless rfl rfl (List.nodup_singleton d)
    fun s st hP a st' ha _ => by
      obtain ⟨u, rfl, h₁, h₂⟩ := roImpl_support (a := s.regs x) (b := s.regs y) ha
      simpa using hQ s st hP u st' h₁ h₂

/-- **Consistency**: hashing the same pair twice (`prog`: `r3 ← H(r1, r2); r4 ← H(r1, r2)`)
gives the same word, with probability one, from every cache. Time `2`, no memory. -/
theorem prog_consistent (C : CostModel) :
    ProbTriple (oneOracle 2 1) roImpl C (fun _ _ => True) (prog (w := w))
      (fun s _ => s.regs 3 = s.regs 4) 2 0 0 := by
  have h₁ := ro_query (w := w) C (d := 3) (x := 1) (y := 2) (P := fun _ _ => True)
    (Q := fun s cache => cache (s.regs 1, s.regs 2) = some (s.regs 3))
    fun s _ _ u _ hu _ => by convert hu using 2 <;> simp
  have h₂ := ro_query (w := w) C (d := 4) (x := 1) (y := 2)
    (P := fun s cache => cache (s.regs 1, s.regs 2) = some (s.regs 3))
    (Q := fun s _ => s.regs 3 = s.regs 4)
    fun s _ hP u _ hu hmono => by
      have := Option.some.inj ((hmono _ _ hP).symm.trans hu)
      simpa using this
  refine (h₁.seq h₂).conseq (fun _ _ h => h) (fun _ _ h => h) ?_ (by simp) (by simp)
  norm_num

/-- The uniform expectation, as a finite average. -/
theorem expect_uniformPMF (f : Word w → ℝ≥0∞) :
    (uniformPMF w).expect f = ∑ v, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * f v := by
  rw [PMF.expect, tsum_fintype]
  rfl

/-- `r3 ← H(r1, r2); r4 ← H(r5, r6)`: hash two pairs. -/
def collide : Stmt Unit w := .seq (.query () [3] [1, 2]) (.query () [4] [5, 6])

theorem collide_straight : (collide (w := w)).Straight := ⟨trivial, trivial⟩

/-- **Collision probability, exactly**: two distinct pairs, neither cached yet, hash to the same
word with probability exactly `2^-w`. -/
theorem collide_prob (C : CostModel) (s : State w) (cache : (CompSpec w).QueryCache)
    (hne : (s.regs 1, s.regs 2) ≠ (s.regs 5, s.regs 6))
    (h₁ : cache (s.regs 1, s.regs 2) = none) (h₂ : cache (s.regs 5, s.regs 6) = none) :
    wp (oneOracle 2 1) roImpl C collide s cache (fun r _ => ind (r.1.regs 3 = r.1.regs 4)) =
      ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hq : ∀ (d x y : Reg) (s' : State w) (c' : (CompSpec w).QueryCache)
      (g : Transcript Unit w → Outcome w → (CompSpec w).QueryCache → ℝ≥0∞),
      wpT (oneOracle 2 1) roImpl C (.query () [d] [x, y]) s' c' g =
        roImpl.callExp (oneOracle 2 1) () [s'.regs x, s'.regs y] c'
          (fun a σ' => g [⟨(), [s'.regs x, s'.regs y], a⟩] (s'.setRegs [d] a, 1, 0, 0) σ') :=
    fun d x y s' c' g => wpT_query_callExp roImpl s' c' rfl rfl (List.nodup_singleton d) g
  rw [wp, collide, wpT_seq, hq]
  unfold Impl.callExp
  rw [roImpl_apply, h₁]
  simp only [PMF.expect_map, Option.elim, hq]
  unfold Impl.callExp
  simp only [setRegs_singleton, regs_setReg_ne _ _ (show (5 : Reg) ≠ 3 by decide),
    regs_setReg_ne _ _ (show (6 : Reg) ≠ 3 by decide)]
  have hl : ∀ x : Word w, ind ([x].length = (oneOracle 2 1).cod ()) = 1 := fun _ => ind_true rfl
  have hc : ∀ x : Word w, (cache.cacheQuery (s.regs 1, s.regs 2) x) (s.regs 5, s.regs 6) = none :=
    fun x => (QueryCache.cacheQuery_of_ne _ _ (Ne.symm hne)).trans h₂
  simp only [hl, one_mul, roImpl_apply, hc, PMF.expect_map, Option.elim, seqOut,
    setRegs_singleton, regs_setReg_self, regs_setReg_ne _ _ (show (3 : Reg) ≠ 4 by decide),
    expect_uniformPMF]
  have hi : ∀ v : Word w, ∑ u : Word w, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * ind (v = u) =
      ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := fun v => by
    rw [Finset.sum_eq_single v (fun u _ hu => by rw [ind_false (Ne.symm hu), mul_zero])
      (by simp), ind_true rfl, mul_one]
  simp only [hi, ← Finset.mul_sum, Word.sum_uniform, mul_one]

/-! ## The VCVio side: the same programs, simulated by VCVio's random oracle -/

/-- A Caliper program as a VCVio computation against `randomOracle`, with fuel `n` and clock
`B`, from machine state `s` and random-oracle cache `cache`. -/
def runRO (c : Stmt Unit w) (n B : ℕ) (s : State w) (cache : (CompSpec w).QueryCache) :
    ProbComp (Option (Option (Res Unit w) × (CompSpec w).QueryCache)) :=
  runVCV (oneOracle 2 1) (compW.impl (liftOpt (ro w)))
    (denote (oneOracle 2 1) CostModel.unit n B c s) cache

/-- **Consistency, in VCVio**: under VCVio's `randomOracle`, the clock-`2` run of `prog`
succeeds with `r3 = r4` with probability one. -/
theorem prog_consistent_pr (s : State w) (cache : (CompSpec w).QueryCache) {n : ℕ}
    (hn : 4 ≤ n) :
    Pr{let x ← runRO prog n 2 s cache}[Succeeds (fun _ r _ => r.1.regs 3 = r.1.regs 4) x] = 1 := by
  unfold runRO
  rw [prEvent_success (by decide) _ 2 prog s cache _ (by simpa [prog, Stmt.depth] using hn)]
  have hmass := ((prog_consistent (w := w) CostModel.unit) s cache trivial).1
  refine le_antisymm (wpT_le_one fun _ _ _ => by
    simpa using mul_le_one' (ind_le_one _) (ind_le_one _)) ?_
  refine le_trans (le_of_eq hmass.symm) (wpT_mono_support fun τ r σ' he _ => ?_)
  have ht : r.2.1 = 2 := by
    simpa [prog, Stmt.staticTime] using he.straight_time_eq prog_straight
  by_cases hq : r.1.regs 3 = r.1.regs 4
  · simpa [ht, hq] using ind_le_one _
  · simp [hq]

/-- **Collision probability, in VCVio**: two distinct uncached pairs collide with VCVio
probability exactly `2^-w`. -/
theorem collide_prob_pr (s : State w) (cache : (CompSpec w).QueryCache)
    (hne : (s.regs 1, s.regs 2) ≠ (s.regs 5, s.regs 6))
    (h₁ : cache (s.regs 1, s.regs 2) = none) (h₂ : cache (s.regs 5, s.regs 6) = none)
    {n : ℕ} (hn : 4 ≤ n) :
    Pr{let x ← runRO collide n 2 s cache}[Succeeds (fun _ r _ => r.1.regs 3 = r.1.regs 4) x] =
      ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold runRO
  rw [prEvent_success (by decide) _ 2 collide s cache _ (by simpa [collide, Stmt.depth] using hn),
    ← collide_prob CostModel.unit s cache hne h₁ h₂, wp]
  refine wpT_congr fun τ r σ' he => ?_
  have ht : r.2.1 = 2 := by
    simpa [collide, Stmt.staticTime] using he.straight_time_eq collide_straight
  simp [ht]

/-! ## Reuse: the same proof in a world with a second oracle -/

/-- **`prog_consistent` in the game world** (the random oracle next to the user's counter),
by `ProbTriple.lift` along the left injection: nothing about `prog` is re-proved. -/
theorem prog_consistent_game (C : CostModel) :
    ProbTriple gameS (roImpl.sum counterImpl) C (fun _ _ => True) ((prog (w := w)).mapO Sum.inl)
      (fun s _ => s.regs 3 = s.regs 4) 2 0 0 :=
  ((prog_consistent C).lift (Embed.inl roImpl counterImpl) (R := fun _ => True)
    (fun _ _ _ => trivial)).conseq (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1)
    le_rfl le_rfl le_rfl

/-- The same, stated against the game's VCVio handler (`world_eq`). -/
theorem prog_consistent_game_vcvio (C : CostModel) :
    ProbTriple gameS (ofHandler gameS gameHandler) C (fun _ _ => True)
      ((prog (w := w)).mapO Sum.inl) (fun s _ => s.regs 3 = s.regs 4) 2 0 0 := by
  rw [world_eq]; exact prog_consistent_game C

/-! ## Running it -/

/-- Run a trial `N` times with real randomness; count successes and `true` answers. -/
def countTrials (N : ℕ) (trial : ProbComp (Option Bool)) : IO (ℕ × ℕ) := do
  let mut ok := 0
  let mut yes := 0
  for _ in List.range N do
    match ← trial.runIO with
    | some b =>
      ok := ok + 1
      if b then yes := yes + 1
    | none => pure ()
  return (ok, yes)

/-- Did the run finish, and is `r3 = r4`? -/
def equalOut {w : ℕ} (x : Option (Option (Res Unit w) × (CompSpec w).QueryCache)) : Option Bool :=
  match x with
  | some (some (_, r), _) => some (r.1.regs 3 == r.1.regs 4)
  | _ => none

/-- Inputs `(0, 0)` and `(1, 0)`: distinct pairs. -/
def distinctInputs : State 4 := (State.init 4).setReg 5 1

-- `prog` hashes `(0, 0)` twice: every one of 1000 runs finishes, with equal answers.
/-- info: (1000, 1000) -/
#guard_msgs in
#eval countTrials 1000 (equalOut <$> runRO (w := 4) prog 4 2 (State.init 4) ∅)
-- `collide` hashes `(0, 0)` and `(1, 0)` into 4-bit words: every run finishes (checked), with
-- about 1000/16 ≈ 62 collisions (printed).
/-- info: 1000 -/
#guard_msgs in
#eval Prod.fst <$> countTrials 1000 (equalOut <$> runRO (w := 4) collide 4 2 distinctInputs ∅)
#eval countTrials 1000 (equalOut <$> runRO (w := 4) collide 4 2 distinctInputs ∅)

end CaliperVCVioExamples.RandomOracle
