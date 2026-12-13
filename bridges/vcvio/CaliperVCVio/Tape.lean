import CaliperVCVio.EvalDist
import VCVio.OracleComp.Constructions.BitVec
import VCVio.OracleComp.Coercions.Add.Basic

/-!
# The tape oracle is VCVio's uniform sampler

The tape (`TapeOp`, `tapeSpec : rand : 0 → 1`) is the only oracle Caliper ships. On the VCVio
side it is `$ᵗ BitVec w`, the canonical uniform sampler on `w`-bit words, as a `StateT Unit`
handler (`tapeHandler`). The identification:

* `toPMF_uniformSample_bitVec`: the PMF fold of `$ᵗ BitVec w` is Caliper's `uniformPMF w`
  (through `evalDist_eq_toPMF` and VCVio's `evalDist_bitVec`);
* `ofHandler'_tapeHandler`: on every well-formed call, `ofHandler' tapeSpec tapeHandler` is
  Caliper's `uniformImpl`; `wpT_tapeHandler`, `ProbTriple.tapeHandler_iff`: every expectation
  and every `ProbTriple` transfers between the two;
* the VCVio spec of a game with randomness is `unifSpec + S.toSpec w`, where VCVio's
  `[unifSpec ⊂ₒ unifSpec + S.toSpec w]` and its lawful version hold (`unifSpec_subSpec`).

Caliper programs reach randomness only through the tape oracle; VCVio game code reaches it only
through `unifSpec`.
-/

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι : Type} {w : ℕ}

/-- **The tape, as a VCVio handler**: one uniform `w`-bit word, no state. -/
def tapeHandler (w : ℕ) : QueryImpl (tapeSpec.toSpec w) (StateT Unit ProbComp) :=
  fun _ => StateT.lift ((fun v : BitVec w => (⟨[v], rfl⟩ : Vec w 1)) <$> ($ᵗ BitVec w))

/-- The PMF fold of VCVio's uniform word sampler is Caliper's uniform word law. -/
theorem toPMF_uniformSample_bitVec (w : ℕ) : toPMF ($ᵗ BitVec w) = uniformPMF w := by
  ext v
  have h := SampleableType.evalDist_bitVec w
  rw [evalDist_eq_toPMF] at h
  have hv := congrArg (fun μ : Measure (BitVec w) => μ {v}) h
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton v),
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton] at hv
  rw [hv, uniformPMF_apply]
  simp

/-- **The tape oracle is VCVio's sampler.** On every well-formed call (no argument words), the
Caliper implementation of the tape handler is Caliper's stateless uniform sampler. -/
theorem ofHandler'_tapeHandler (o : TapeOp) (x : List (Word w)) (st : Unit)
    (hx : x.length = tapeSpec.dom o) :
    ofHandler' tapeSpec (tapeHandler w) o x st = uniformImpl o x st := by
  unfold ofHandler'
  rw [dite_eq_left hx]
  show PMF.map _ (toPMF (StateT.lift _ st)) = _
  simp only [StateT.lift]
  rw [toPMF_bind]
  erw [toPMF_map]
  rw [toPMF_uniformSample_bitVec]
  simp only [toPMF_pure]
  erw [PMF.bind_pure_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-! ## Agreement on well-formed calls -/

/-- Two implementations that agree on every well-formed call give every recorded transcript of
a run the same weight. -/
theorem trace_congr_wellFormed {σ : Type} {S : OSpec ι} {I J : Impl ι σ w}
    (hIJ : ∀ o x st, x.length = S.dom o → I o x st = J o x st) :
    ∀ (τ : Transcript ι w), (∀ q ∈ τ, q.arg.length = S.dom q.o) →
      ∀ σ₀ σ', trace I σ₀ τ σ' = trace J σ₀ τ σ' := by
  intro τ
  induction τ with
  | nil => intro _ σ₀ σ'; rfl
  | cons q τ ih =>
    intro hτ σ₀ σ'
    simp only [trace_cons]
    rw [hIJ q.o q.arg σ₀ (hτ q (List.mem_cons_self))]
    congr 1; funext σ₁
    rw [ih (fun q' hq' => hτ q' (List.mem_cons_of_mem _ hq'))]

/-- **Implementations agreeing on well-formed calls have the same `wpT`.** `Exec` only ever
makes well-formed calls (`Exec.query_arity`). -/
theorem wpT_congr_wellFormed {σ : Type} {S : OSpec ι} {C : CostModel} {I J : Impl ι σ w}
    (hIJ : ∀ o x st, x.length = S.dom o → I o x st = J o x st) (c : Stmt ι w) (s : State w)
    (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C c s σ₀ f = wpT S J C c s σ₀ f := by
  unfold wpT
  congr 1; funext τ; congr 1; funext σ'
  rcases hr : res S C c s τ with _ | r
  · simp
  · have he := res_eq_some_iff.mp hr
    rw [trace_congr_wellFormed hIJ τ (fun q hq => (he.query_arity q hq).1)]

/-- **Every expectation transfers between the tape handler and Caliper's uniform tape.** -/
theorem wpT_tapeHandler (C : CostModel) (c : Stmt TapeOp w) (s : State w)
    (f : Transcript TapeOp w → Outcome w → Unit → ℝ≥0∞) :
    wpT tapeSpec (ofHandler' tapeSpec (tapeHandler w)) C c s () f =
      wpT tapeSpec uniformImpl C c s () f :=
  wpT_congr_wellFormed (fun o x st hx => ofHandler'_tapeHandler o x st hx) c s () f

/-- **A `ProbTriple` holds against the tape handler iff it holds against `uniformImpl`.** -/
theorem ProbTriple.tapeHandler_iff {C : CostModel} {P Q : State w → Unit → Prop}
    {c : Stmt TapeOp w} {T : ℝ≥0∞} {D M : ℤ} :
    ProbTriple tapeSpec (ofHandler' tapeSpec (tapeHandler w)) C P c Q T D M ↔
      ProbTriple tapeSpec uniformImpl C P c Q T D M := by
  unfold ProbTriple
  simp only [wp]
  constructor
  · intro h s σ₀ hP
    obtain ⟨h1, h2⟩ := h s σ₀ hP
    rw [wpT_tapeHandler] at h1 h2
    exact ⟨h1, h2⟩
  · intro h s σ₀ hP
    obtain ⟨h1, h2⟩ := h s σ₀ hP
    rw [← wpT_tapeHandler] at h1 h2
    exact ⟨h1, h2⟩

/-- The tape handler is lossless (VCVio's sampler never aborts). -/
theorem tapeHandler_lossless : (ofHandler' tapeSpec (tapeHandler w)).Lossless tapeSpec :=
  ofHandler'_lossless _ _

/-! ## Randomness on the VCVio side -/

/-- VCVio's randomness oracle sits inside every game spec `unifSpec + S.toSpec w`, lawfully:
the instances `seededFork`, `generateSeed` and the `ProbComp` lift need. -/
theorem unifSpec_subSpec (S : OSpec ι) :
    Nonempty (unifSpec ⊂ₒ unifSpec + S.toSpec w) ∧
      Nonempty (unifSpec ˡ⊂ₒ unifSpec + S.toSpec w) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

end CaliperVCVio
