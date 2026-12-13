import Caliper.Link
import Caliper.Uniform

/-!
# Worked example: linking one half of a sum world

`ProbTriple.link` end to end. A program `mixC` calls two oracles, the tape (`inl`) and a
`salt` oracle (`inr`, no argument, one answer word), and is specified once against the sum
world `uniformImpl.sum saltIdeal`, where the salt is a fresh uniform word. The salt oracle is
then implemented by Caliper code, `saltH`, which draws the salt from the tape itself:

* `saltH_implements`: `saltH` implements `saltIdeal` in the tape world, at cost `1`, with
  no private state;
* `Implements.sum_pass` lifts it to the sum handler `Handler.sum Handler.pass saltH`, which
  passes tape calls through;
* `mixC_spec` is the spec in the sum world (the `xor` lands in register `2`, `mixPost`), and
  `mixC_link_spec` the same spec for the linked program `mixC.link saltH`, a tape-only
  program, from `ProbTriple.link`, with nothing about `mixC` re-proved.
-/

open scoped ENNReal

namespace CaliperExamples.Linking

open Caliper

variable {w : ℕ}

/-- The salt oracle: no argument, one answer word. -/
def saltSpec : OSpec Unit := ⟨fun _ => 0, fun _ => 1⟩

/-- The salt oracle's ideal world: a fresh uniform word per call. -/
noncomputable def saltIdeal : Impl Unit Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

theorem saltIdeal_lossless : (saltIdeal (w := w)).Lossless saltSpec := by
  intro o x st _
  have hJ : saltIdeal (w := w) o x st = (uniformPMF w).map fun v => some ([v], ()) := rfl
  have := Impl.callExp_map (SJ := saltSpec) (φ := fun _ _ => 1) hJ
  rw [Impl.callExp_eq_tsum] at this
  simp only [mul_one] at this
  rw [this]
  simp [saltSpec]

/-- **The salt handler**: draw the salt from the tape into the destination. -/
def saltH : Handler TapeOp Unit w := fun _ dsts _ => Stmt.rand (dsts.headD 0)

/-- The program's registers are `0`, `1`, `2`; the handler needs no private state. -/
abbrev F : Footprint := Footprint.above 3 0

/-- **`saltH` implements the salt oracle** in the tape world: one draw per call, no memory. -/
theorem saltH_implements (C : CostModel) :
    Implements tapeSpec uniformImpl C saltSpec saltIdeal (saltH (w := w)) F (fun _ _ => ())
      (fun _ => True) 1 0 where
  inv_local _ _ _ _ := trivial
  writes _ dsts _ cs r _ hw := by
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp cs.2.1
    simpa [saltH, Stmt.Writes] using hw
  touches _ _ _ _ _ ht := by simp [saltH] at ht
  safe _ dsts _ cs s τ s' t d p _ he := by
    obtain ⟨d', rfl⟩ := List.length_eq_one_iff.mp cs.2.1
    obtain ⟨v, -, -, rfl, rfl, rfl⟩ := (Exec.rand_iff rfl rfl).mp he
    exact ⟨trivial, le_rfl, rfl, le_rfl⟩
  α_local _ _ _ _ := rfl
  dist _ dsts args cs s σ₀ _ φ := by
    cases σ₀
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp cs.2.1
    have hJ : saltIdeal (w := w) () (args.map s.regs) () =
        (uniformPMF w).map fun v => some ([v], ()) := rfl
    rw [Impl.callExp_map hJ]
    simp only [saltH, List.headD_cons, wp_rand, List.map_cons, List.map_nil, regs_setReg_self]
    rw [PMF.expect, tsum_fintype]
    simp [uniformPMF_apply, saltSpec]

/-- The program: a tape word in `0`, a salt in `1`, their `xor` in `2`. -/
def mixC : Stmt (TapeOp ⊕ Unit) w :=
  .query (.inl .rand) [0] [] ;; .query (.inr ()) [1] [] ;; .bin .xor 2 0 1

/-- The program's postcondition: register `2` holds the `xor` of the two words. It reads
only the program's own registers. -/
def mixPost (s : State w) : Prop := s.regs 2 = s.regs 0 ^^^ s.regs 1

theorem mixPost_blind {s s' : State w} (h : F.AgreeOff s s') (hq : mixPost s) : mixPost s' := by
  have e : ∀ r : ℕ, r < 3 → s.regs r = s'.regs r := fun r hr =>
    h.1 r (by simp [Footprint.above]; omega)
  simp only [mixPost] at hq ⊢
  rw [← e 2 (by norm_num), ← e 0 (by norm_num), ← e 1 (by norm_num)]
  exact hq

/-- **The spec in the sum world**: two calls and an `xor`, no memory. -/
theorem mixC_spec (C : CostModel) :
    ProbTriple (tapeSpec.sum saltSpec) (uniformImpl.sum saltIdeal) C (fun _ _ => True)
      (mixC (w := w)) (fun s _ => mixPost s) (1 + (1 + C.bin .xor)) 0 0 := by
  have hL := (uniformImpl_lossless (w := w)).sum saltIdeal_lossless
  have h₁ := ProbTriple.query_of_lossless (C := C) (P := fun _ _ => True)
    (Q := fun _ _ => True) (o := .inl .rand) (dsts := [0]) (args := []) hL rfl rfl
    (List.nodup_singleton _) fun _ _ _ _ _ _ _ => trivial
  have h₂ := ProbTriple.query_of_lossless (C := C) (P := fun _ _ => True)
    (Q := fun _ _ => True) (o := .inr ()) (dsts := [1]) (args := []) hL rfl rfl
    (List.nodup_singleton _) fun _ _ _ _ _ _ _ => trivial
  have h₃ : ProbTriple (tapeSpec.sum saltSpec) (uniformImpl.sum saltIdeal) C (fun _ _ => True)
      (.bin .xor 2 0 1 : Stmt (TapeOp ⊕ Unit) w) (fun s _ => mixPost s) (C.bin .xor) 0 0 :=
    ProbTriple.of_exec fun _ _ _ =>
      ⟨_, _, _, _, .bin, by simp [mixPost, BinOp.eval], le_rfl, le_rfl, by simp⟩
  have := h₁.seq (h₂.seq h₃)
  refine this.conseq (fun _ _ h => h) (fun _ _ h => h) le_rfl (by simp) (by simp)

/-- **The linked program's spec**, a tape-only statement, by `ProbTriple.link`: the salt
call is now a tape draw, at the same price, and the postcondition carries over unchanged. -/
theorem mixC_link_spec (C : CostModel) :
    ProbTriple tapeSpec uniformImpl C (fun _ _ => True) ((mixC (w := w)).link saltH)
      (fun s _ => mixPost s) (1 + (1 + C.bin .xor)) 0 0 := by
  have h := ProbTriple.link (β := fun _ => ()) (c := mixC (w := w))
    ((saltH_implements C).sum_pass le_rfl) le_rfl
    (by simp [mixC, Stmt.Avoids, Footprint.above])
    (by simp [mixC, Stmt.WellArity, OSpec.sum, tapeSpec, saltSpec])
    (fun _ _ _ h hq => mixPost_blind h hq) (mixC_spec C)
  refine h.conseq (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ h => h.2) (by simp) le_rfl
    (by simp)

/-- The linked program is the expected tape program: two draws and the `xor`. -/
example : (mixC (w := w)).link saltH =
    (.query .rand [0] [] ;; Stmt.rand 1 ;; .bin .xor 2 0 1) := rfl

end CaliperExamples.Linking
