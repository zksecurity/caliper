import CaliperOracle.Tape

/-!
# Probabilistic tape adequacy

The one bridge between the old measure on infinite tapes and the oracle machine's countable
transcript sums (design of record `docs/design/oracles.md` §8, step 12 of §14).

* **`uniform_adequacy`.** The old probability of any property of a safely terminating
  outcome, `Caliper.resultProb`, equals the expectation of its indicator under the exact
  cursor-carrying sampler `uniformCursor`, started at the old cursor. Proof:
  1. the old event is the disjoint union, over terminating transcripts `τ` of the translated
     program, of the tape cylinders `cyl pos τ` fixing the `|τ|` words read from the cursor
     (`fixedTape_adequacy` in its two halves `exec_ofOld` and `Exec.toOld`, and the
     replay characterization `tapeD_replay_eq_some`); disjointness is old determinism;
  2. each cylinder has mass `trace uniformImpl () τ ()` (`uniformTape_cyl`, a finite
     product of the product measure, `Measure.infinitePi_pi`);
  3. countable additivity over `Transcript TapeOp w`, which is countable.
* **`ProbTriple.of_legacy` / `ProbTriple.to_legacy`.** Old probabilistic triples are exactly
  the new ones against `uniformCursor` (assertions read the cursor through `State.toOld`).
  The expected-time half goes through the runtime law: `wp` of the running time is the
  `ℕ`-part of `runTimePMF`'s expectation (`wp_time_eq`), and the `∞` atom vanishes under
  almost-sure termination.
* **Old results flow in unchanged**, e.g. `Caliper.retryZero_spec` (`retryZero_spec_of_legacy`).

This is the only module of the library that uses `Caliper/TapeMeasure.lean`-level measure
theory (`uniformTape`, `runTimePMF`).
-/

open MeasureTheory
open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel RandomTape)

variable {w : ℕ}

/-! ## Transcripts of the tape port are countable -/

instance : Countable TapeOp :=
  Function.Injective.countable (f := fun _ : TapeOp => ()) fun a b _ => by cases a; cases b; rfl

instance : Countable (Query TapeOp w) :=
  Function.Injective.countable (f := fun q : Query TapeOp w => (q.o, q.arg, q.ans)) fun q q' h => by
    obtain ⟨o, x, a⟩ := q
    obtain ⟨o', x', a'⟩ := q'
    cases o; cases o'
    simp only [Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h; rfl

/-! ## Tape cylinders of a transcript -/

/-- The answer recorded at position `i` of a transcript (`[]` past its end). -/
def ansAt (τ : Transcript TapeOp w) (i : ℕ) : List (Word w) := ((τ[i]?).map Query.ans).getD []

@[simp] theorem ansAt_cons_zero (q : Query TapeOp w) (τ : Transcript TapeOp w) :
    ansAt (q :: τ) 0 = q.ans := rfl

@[simp] theorem ansAt_cons_succ (q : Query TapeOp w) (τ : Transcript TapeOp w) (i : ℕ) :
    ansAt (q :: τ) (i + 1) = ansAt τ i := rfl

theorem ansAt_eq (τ : Transcript TapeOp w) (i : ℕ) (h : i < τ.length) : ansAt τ i = τ[i].ans := by
  simp [ansAt, List.getElem?_eq_getElem h]

/-- The tapes whose words from cursor `pos` on are the answers recorded in `τ`: a finite
product set of the product measure. -/
def cyl (pos : ℕ) (τ : Transcript TapeOp w) : Set (RandomTape w) :=
  Set.pi ↑((Finset.range τ.length).map (addLeftEmbedding pos))
    (fun j => {v | ansAt τ (j - pos) = [v]})

theorem mem_cyl {pos : ℕ} {τ : Transcript TapeOp w} {tape : RandomTape w} :
    tape ∈ cyl pos τ ↔ ∀ i < τ.length, ansAt τ i = [tape (pos + i)] := by
  simp only [cyl, Set.mem_pi, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range,
    addLeftEmbedding_apply, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    simpa using h (pos + i) ⟨i, hi, rfl⟩
  · rintro h _ ⟨i, hi, rfl⟩
    simpa using h i hi

theorem mem_cyl_nil {pos : ℕ} {tape : RandomTape w} : tape ∈ cyl pos ([] : Transcript TapeOp w) :=
  mem_cyl.mpr fun _ h => absurd h (Nat.not_lt_zero _)

theorem mem_cyl_cons {pos : ℕ} {q : Query TapeOp w} {τ : Transcript TapeOp w}
    {tape : RandomTape w} :
    tape ∈ cyl pos (q :: τ) ↔ q.ans = [tape pos] ∧ tape ∈ cyl (pos + 1) τ := by
  rw [mem_cyl, mem_cyl]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem measurableSet_cyl (pos : ℕ) (τ : Transcript TapeOp w) : MeasurableSet (cyl pos τ) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete

/-- **What the fixed tape accepts.** Replaying a transcript against `tapeD tape` succeeds
exactly on the cylinder of the transcript, and then advances the cursor by its length. -/
theorem tapeD_replay_eq_some {tape : RandomTape w} {pos pos' : ℕ} {τ : Transcript TapeOp w} :
    (tapeD tape).replay pos τ = some pos' ↔ pos' = pos + τ.length ∧ tape ∈ cyl pos τ := by
  induction τ generalizing pos with
  | nil =>
    simp only [DImpl.replay_nil, Option.some.injEq, List.length_nil, Nat.add_zero]
    exact ⟨fun h => ⟨h.symm, mem_cyl_nil⟩, fun h => h.1.symm⟩
  | cons q τ ih =>
    rw [DImpl.replay_cons, tapeD_apply, mem_cyl_cons]
    dsimp only
    by_cases hq : [tape pos] = q.ans
    · rw [ite_eq_left hq, ih]
      simp only [List.length_cons, hq, true_and]
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨by omega, h⟩
      · rintro ⟨rfl, h⟩; exact ⟨by omega, h⟩
    · rw [ite_eq_right hq]
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ h; exact absurd h.symm hq

/-! ## The mass of a cylinder -/

theorem uniformWord_ans (l : List (Word w)) :
    Caliper.uniformWord w {v | l = [v]} = if l.length = 1 then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  by_cases h : l.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
    have : {v : Word w | [a] = [v]} = {a} := by
      ext v; simp [eq_comm]
    rw [this, Caliper.uniformWord_singleton]
    simp
  · have : {v : Word w | l = [v]} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro rfl; exact h rfl
    rw [this, measure_empty]
    simp [h]

/-- The uniform weight as a product over transcript positions. -/
theorem trace_uniform_prod (τ : Transcript TapeOp w) :
    trace uniformImpl () τ () =
      ∏ i ∈ Finset.range τ.length,
        (if (ansAt τ i).length = 1 then ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
  induction τ with
  | nil => simp
  | cons q τ ih =>
    rw [trace_cons, tsum_eq_single () (fun u hu => absurd rfl hu), uniformImpl_apply, ih,
      List.length_cons, Finset.prod_range_succ', mul_comm]
    simp only [ansAt_cons_succ, ansAt_cons_zero]
    rfl

/-- **The mass of a transcript's cylinder is its weight under the uniform sampler.** -/
theorem uniformTape_cyl (pos : ℕ) (τ : Transcript TapeOp w) :
    Caliper.uniformTape w (cyl pos τ) = trace uniformImpl () τ () := by
  classical
  rw [Caliper.uniformTape, cyl, Measure.infinitePi_pi (μ := fun _ : ℕ => Caliper.uniformWord w)
    (fun _ _ => MeasurableSet.of_discrete), Finset.prod_map, trace_uniform_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [addLeftEmbedding_apply, Nat.add_sub_cancel_left]
  rw [uniformWord_ans]

/-! ## Uniform adequacy -/

/-- Two answers at the tape port with the same arguments and answers are the same. -/
theorem Query.tape_ext {q q' : Query TapeOp w} (ha : q.arg = q'.arg) (hb : q.ans = q'.ans) :
    q = q' := by
  obtain ⟨o, x, a⟩ := q
  obtain ⟨o', x', a'⟩ := q'
  cases o; cases o'
  simp only at ha hb
  subst ha hb; rfl

/-- **Uniform adequacy.** The old probability of a property of the safely terminating
outcome is the new expectation of its indicator under the exact cursor-carrying sampler,
started at the old cursor. -/
theorem uniform_adequacy (C : CostModel) (c : Caliper.Stmt w) (s : Caliper.State w)
    (Q : Caliper.State w → ℕ → ℤ → ℤ → Prop) :
    Caliper.resultProb C c s Q =
      wp tapeSpec uniformCursor (OCost.ofCost C) (ofOld c) (State.ofOld s) s.tapePos
        (fun r n => ind (Q (r.1.toOld n) r.2.1 r.2.2.1 r.2.2.2)) := by
  classical
  -- The terminating transcripts whose outcome satisfies `Q` (read at the final cursor).
  let G : Transcript TapeOp w → Prop := fun τ =>
    ∃ r, res tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ = some r ∧
      Q (r.1.toOld (s.tapePos + τ.length)) r.2.1 r.2.2.1 r.2.2.2
  let F : Transcript TapeOp w → Set (RandomTape w) := fun τ => {tape | G τ ∧ tape ∈ cyl s.tapePos τ}
  -- An old run with outcome `r` from the cylinder of a terminating transcript.
  have old_of : ∀ τ tape, tape ∈ F τ → ∃ r : Outcome w,
      res tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ = some r ∧
      Caliper.Exec C tape c s (r.1.toOld (s.tapePos + τ.length)) r.2.1 r.2.2.1 r.2.2.2 ∧
      Q (r.1.toOld (s.tapePos + τ.length)) r.2.1 r.2.2.1 r.2.2.2 := by
    rintro τ tape ⟨⟨r, hres, hq⟩, hcyl⟩
    have he := res_eq_some_iff.mp hres
    have hr : (tapeD tape).replay s.tapePos τ = some (s.tapePos + τ.length) :=
      tapeD_replay_eq_some.mpr ⟨rfl, hcyl⟩
    exact ⟨r, hres, he.toOld c rfl _ _ hr, hq⟩
  have hE : {tape | ∃ s' t d p, Caliper.Exec C tape c s s' t d p ∧ Q s' t d p} = ⋃ τ, F τ := by
    ext tape
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s', t, d, p, he, hq⟩
      obtain ⟨τ, he', hr⟩ := exec_ofOld he
      obtain ⟨hpos, hcyl⟩ := tapeD_replay_eq_some.mp hr
      refine ⟨τ, ⟨(State.ofOld s', t, d, p), res_of_exec he', ?_⟩, hcyl⟩
      rw [← hpos]; exact hq
    · rintro ⟨τ, hF⟩
      obtain ⟨r, -, he, hq⟩ := old_of τ tape hF
      exact ⟨_, _, _, _, he, hq⟩
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro τ τ' hne
    refine Set.disjoint_left.mpr fun tape h₁ h₂ => hne ?_
    obtain ⟨r, hres, he, -⟩ := old_of τ tape h₁
    obtain ⟨r', hres', he', -⟩ := old_of τ' tape h₂
    have hlen : τ.length = τ'.length := by
      have := congrArg Caliper.State.tapePos (he.deterministic he').1
      simp only [State.tapePos_toOld] at this
      omega
    have harg : ∀ (ρ : Transcript TapeOp w) (r : Outcome w),
        res tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) ρ = some r →
        ∀ q ∈ ρ, q.arg = [] := by
      intro ρ r hr q hq
      exact List.eq_nil_of_length_eq_zero ((res_eq_some_iff.mp hr).query_arity q hq).1
    have hc₁ := mem_cyl.mp h₁.2
    have hc₂ := mem_cyl.mp h₂.2
    refine List.ext_getElem hlen fun i hi hi' => Query.tape_ext ?_ ?_
    · rw [harg τ r hres _ (List.getElem_mem hi), harg τ' r' hres' _ (List.getElem_mem hi')]
    · rw [← ansAt_eq τ i hi, ← ansAt_eq τ' i hi', hc₁ i hi, hc₂ i hi']
  have hmeas : ∀ τ, MeasurableSet (F τ) := by
    intro τ
    by_cases hG : G τ
    · have : F τ = cyl s.tapePos τ := by ext tape; simp [F, hG]
      rw [this]; exact measurableSet_cyl _ _
    · have : F τ = ∅ := by ext tape; simp [F, hG]
      rw [this]; exact MeasurableSet.empty
  have hF : ∀ τ, Caliper.uniformTape w (F τ) =
      trace uniformImpl () τ () * ev (res tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ)
        (fun r => ind (Q (r.1.toOld (s.tapePos + τ.length)) r.2.1 r.2.2.1 r.2.2.2)) := by
    intro τ
    cases hres : res tapeSpec (OCost.ofCost C) (ofOld c) (State.ofOld s) τ with
    | none =>
      have : F τ = ∅ := by
        ext tape; simp only [F, G, hres, reduceCtorEq, false_and, exists_false,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      rw [this, measure_empty, ev_none, mul_zero]
    | some r =>
      rw [ev_some]
      by_cases hq : Q (r.1.toOld (s.tapePos + τ.length)) r.2.1 r.2.2.1 r.2.2.2
      · have : F τ = cyl s.tapePos τ := by
          ext tape; simp only [F, G, hres, Option.some.injEq, exists_eq_left', hq, true_and,
            Set.mem_ofPred_eq]
        rw [this, uniformTape_cyl, ind_true hq, mul_one]
      · have : F τ = ∅ := by
          ext tape; simp only [F, G, hres, Option.some.injEq, exists_eq_left', hq, false_and,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false]
        rw [this, measure_empty, ind_false hq, mul_zero]
  rw [Caliper.resultProb, hE, measure_iUnion hdisj hmeas, wp, wpT_uniformCursor]
  unfold wpT
  congr 1; funext τ
  rw [tsum_eq_single () (fun u hu => absurd rfl hu), hF]

/-! ## Expected running time -/

/-- Countable sums commute with the terminating-run expectation. -/
private theorem wp_tsum_nat {σ : Type} {S : OSpec TapeOp} {I : Impl TapeOp σ w}
    {C : OCost TapeOp} {c : Stmt TapeOp w} {s : State w} {σ₀ : σ}
    (g : ℕ → Outcome w → σ → ℝ≥0∞) :
    wp S I C c s σ₀ (fun r σ' => ∑' n, g n r σ') = ∑' n, wp S I C c s σ₀ (g n) := by
  unfold wp wpT
  simp_rw [ev_tsum, ← ENNReal.tsum_mul_left]
  calc ∑' τ, ∑' σ', ∑' n, trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => g n r σ')
      = ∑' τ, ∑' n, ∑' σ', trace I σ₀ τ σ' * ev (res S C c s τ) (fun r => g n r σ') := by
        congr 1; funext τ; exact tsum_comm
    _ = _ := tsum_comm

/-- **The expected running time under `uniformCursor` is the finite part of the old
runtime law's expectation.** -/
theorem wp_time_eq (C : CostModel) (c : Caliper.Stmt w) (s : Caliper.State w) :
    wp tapeSpec uniformCursor (OCost.ofCost C) (ofOld c) (State.ofOld s) s.tapePos
        (fun r _ => (r.2.1 : ℝ≥0∞)) =
      ∑' t : ℕ, Caliper.runTimePMF C c s (t : ℕ∞) * (t : ℝ≥0∞) := by
  classical
  have hsplit : ∀ r : Outcome w, (r.2.1 : ℝ≥0∞) = ∑' t : ℕ, (t : ℝ≥0∞) * ind (r.2.1 = t) := by
    intro r
    rw [tsum_eq_single r.2.1]
    · rw [ind_true rfl, mul_one]
    · intro t ht; rw [ind_false (Ne.symm ht), mul_zero]
  rw [show (fun (r : Outcome w) (_ : ℕ) => (r.2.1 : ℝ≥0∞)) =
      fun r _ => ∑' t : ℕ, (t : ℝ≥0∞) * ind (r.2.1 = t) from by funext r _; exact hsplit r]
  rw [wp_tsum_nat]
  congr 1; funext t
  rw [wp_const_mul, mul_comm]
  congr 1
  have := uniform_adequacy C c s (fun _ t' _ _ => t' = t)
  rw [← this, Caliper.runTimePMF_apply, Caliper.resultProb]
  congr 1
  ext tape
  simp only [Set.mem_ofPred_eq, Caliper.runTime_eq_coe_iff]
  constructor
  · rintro ⟨s', t', d, p, he, rfl⟩; exact ⟨s', d, p, he⟩
  · rintro ⟨s', d, p, he⟩; exact ⟨s', t, d, p, he, rfl⟩

/-- The expected time of the old runtime law bounds the new expected time. -/
theorem wp_time_le_expect (C : CostModel) (c : Caliper.Stmt w) (s : Caliper.State w) :
    wp tapeSpec uniformCursor (OCost.ofCost C) (ofOld c) (State.ofOld s) s.tapePos
        (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ (Caliper.runTimePMF C c s).expect ENat.toENNReal := by
  rw [wp_time_eq, PMF.expect]
  have := tsum_comp_le_tsum_of_injective (Nat.cast_injective (R := ℕ∞))
    (fun x : ℕ∞ => Caliper.runTimePMF C c s x * x.toENNReal)
  simpa using this

/-- Under almost-sure termination (no mass at `∞`), the two expected times agree. -/
theorem expect_eq_wp_time (C : CostModel) (c : Caliper.Stmt w) (s : Caliper.State w)
    (htop : Caliper.runTimePMF C c s ⊤ = 0) :
    (Caliper.runTimePMF C c s).expect ENat.toENNReal =
      wp tapeSpec uniformCursor (OCost.ofCost C) (ofOld c) (State.ofOld s) s.tapePos
        (fun r _ => (r.2.1 : ℝ≥0∞)) := by
  rw [wp_time_eq, PMF.expect]
  have h := (Nat.cast_injective (R := ℕ∞)).tsum_eq
    (f := fun x : ℕ∞ => Caliper.runTimePMF C c s x * x.toENNReal) (by
      intro x hx
      cases x using ENat.recTopCoe with
      | top => simp [htop] at hx
      | coe n => exact ⟨n, rfl⟩)
  simpa using h.symm

/-! ## Old probabilistic triples are new ones -/

/-- **Old probabilistic triples hold against the exact cursor-carrying sampler**, with the
cursor visible to the assertions through `State.toOld`. -/
theorem ProbTriple.of_legacy {C : CostModel} {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w}
    {T : ℝ≥0∞} {D M : ℤ} (h : Caliper.ProbTriple C P c Q T D M) :
    ProbTriple tapeSpec uniformCursor (OCost.ofCost C) (fun s n => P (s.toOld n)) (ofOld c)
      (fun s n => Q (s.toOld n)) T D M := by
  intro s n hs
  obtain ⟨hae, ht⟩ := h _ hs
  refine ⟨?_, ?_⟩
  · refine (uniform_adequacy C c (s.toOld n) (fun s' _ d p => Q s' ∧ d ≤ D ∧ p ≤ M)).symm.trans ?_
    exact (mem_ae_iff_prob_eq_one (Caliper.measurableSet_exec C c _ _)).mp hae
  · exact (wp_time_le_expect C c (s.toOld n)).trans ht

/-- **The converse**: a triple against `uniformCursor` of a translated program, with
assertions read through `State.toOld`, is an old probabilistic triple. -/
theorem ProbTriple.to_legacy {C : CostModel} {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w}
    {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple tapeSpec uniformCursor (OCost.ofCost C) (fun s n => P (s.toOld n)) (ofOld c)
      (fun s n => Q (s.toOld n)) T D M) :
    Caliper.ProbTriple C P c Q T D M := by
  intro s hs
  obtain ⟨hmass, ht⟩ := h (State.ofOld s) s.tapePos hs
  have hprob : Caliper.resultProb C c s (fun s' _ d p => Q s' ∧ d ≤ D ∧ p ≤ M) = 1 :=
    (uniform_adequacy C c s _).trans hmass
  have hae := (mem_ae_iff_prob_eq_one (Caliper.measurableSet_exec C c s
    (fun s' _ d p => Q s' ∧ d ≤ D ∧ p ≤ M))).mpr hprob
  refine ⟨hae, ?_⟩
  have htop : Caliper.runTimePMF C c s ⊤ = 0 := by
    apply (Caliper.runTimePMF_top_eq_zero_iff C c s).mpr
    filter_upwards [hae] with tape ⟨s', t, d, p, he, _⟩
    exact ⟨s', t, d, p, he⟩
  rw [expect_eq_wp_time C c s htop]
  exact ht

/-- Old and new probabilistic triples of a translated program are the same judgment. -/
theorem ProbTriple.legacy_iff {C : CostModel} {P Q : Caliper.State w → Prop} {c : Caliper.Stmt w}
    {T : ℝ≥0∞} {D M : ℤ} :
    Caliper.ProbTriple C P c Q T D M ↔
      ProbTriple tapeSpec uniformCursor (OCost.ofCost C) (fun s n => P (s.toOld n)) (ofOld c)
        (fun s n => Q (s.toOld n)) T D M :=
  ⟨ProbTriple.of_legacy, ProbTriple.to_legacy⟩

/-! ## Imported unchanged: unbounded retry -/

/-- `Caliper.retryZero_spec`, imported unchanged into the oracle machine: against the
counting sampler, and (cursor-blind) against the stateless one, with the old numbers. -/
theorem retryZero_spec_of_legacy (C : CostModel) (r : Reg) :
    ProbTriple tapeSpec uniformImpl (OCost.ofCost C) (fun _ _ => True) (ofOld (Caliper.retryZero (w := w) r))
      (fun s _ => s.regs r = 0) ((2 ^ w : ℕ) * (C.rand + C.branch) : ℝ≥0∞) 0 0 :=
  ProbTriple.uniformCursor_iff.mp (ProbTriple.of_legacy (Caliper.retryZero_spec (w := w) C r))

end Caliper.Oracle
