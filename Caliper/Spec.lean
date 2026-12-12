import Caliper.ProbTriple

/-!
# Specifications: what a program must do and what it may cost

The verifier's statement of a runtime and memory specification, for the oracle machine. A
`Spec` fixes, once for every selected bound, the interface, the implementation of the oracles,
the cost model, the input type, the precondition and the postcondition, and selects a time
bound, a memory bound, or both. `Spec.Holds Sp c` says that `c` meets every selected bound for
every input.

The two bounds are proved separately, as the two halves of `ProbTriple`:

* `ProbTimeTriple S I C P c Q T`: mass one on `Q` (almost-sure safe termination with the
  postcondition) and expected running time at most `T`;
* `ProbSpaceTriple S I C P c Q D M`: mass one on `Q` together with the memory bounds, net
  `d ≤ D` and peak `p ≤ M`.

`ProbTimeTriple.and_space` recombines them into one `ProbTriple`: two almost-sure events
intersect almost surely (`wp_ind_and_eq_one`, from monotonicity, additivity and the Kraft
bound of `wp`). So `Spec.Holds.probTriple` gives, when both bounds are selected, one
`ProbTriple` of the program, about the same executions under the same law.

A deterministic program's separately proved `TimeTriple` and `SpaceTriple` (query-free runs)
give the two halves under every implementation, with any hidden-state invariant framed
(`ProbTimeTriple.of_timeTriple`, `ProbSpaceTriple.of_spaceTriple`, by the same point
evaluation `wp_of_exec_nil` as `ProbTriple.of_triple`), and so `Spec.Holds`.

Nothing here depends on Concrete. A claim that some program meeting a `Spec` was written out
in the build and can be read back is the opt-in `ConcreteRuntime` of the separate library
`CaliperConcrete` (`docs/concrete-programs.md`).
-/

open scoped ENNReal

namespace Caliper

variable {ι σ : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

/-! ## The two halves of `ProbTriple` -/

/-- **The time half of `ProbTriple`.** From every initial machine and hidden state satisfying
`P`, `c` terminates safely with `Q` almost surely, and its expected running time is at most
`T`. Nothing is said about memory. -/
def ProbTimeTriple (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℝ≥0∞) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ')) = 1 ∧
    wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ T

/-- **The memory half of `ProbTriple`.** From every initial machine and hidden state
satisfying `P`, `c` terminates safely with `Q`, net buffer growth at most `D` and peak growth
at most `M`, almost surely. Nothing is said about time. -/
def ProbSpaceTriple (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1

section halves

variable {I : Impl ι σ w}

/-- **Two almost-sure events intersect almost surely.** `ind A ≤ ind (A ∧ B) + ind ¬B`, and
`¬B` has mass zero (`wp_ind_compl_eq_zero`); the total mass is at most one (Kraft). -/
theorem wp_ind_and_eq_one {c : Stmt ι w} {s : State w} {σ₀ : σ} {A B : Outcome w → σ → Prop}
    (hA : wp S I C c s σ₀ (fun r σ' => ind (A r σ')) = 1)
    (hB : wp S I C c s σ₀ (fun r σ' => ind (B r σ')) = 1) :
    wp S I C c s σ₀ (fun r σ' => ind (A r σ' ∧ B r σ')) = 1 := by
  classical
  apply le_antisymm (wp_le_one fun _ _ => ind_le_one _)
  have hB' := wp_ind_compl_eq_zero hB
  calc (1 : ℝ≥0∞) = wp S I C c s σ₀ (fun r σ' => ind (A r σ')) := hA.symm
    _ ≤ wp S I C c s σ₀ (fun r σ' => ind (A r σ' ∧ B r σ') + ind (¬ B r σ')) := by
      apply wp_mono
      intro r σ'
      by_cases ha : A r σ' <;> by_cases hb : B r σ' <;> simp [ha, hb]
    _ = wp S I C c s σ₀ (fun r σ' => ind (A r σ' ∧ B r σ')) := by
      rw [wp_add, hB', add_zero]

/-- Forget the memory bounds of a probabilistic triple. -/
theorem ProbTriple.time {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) : ProbTimeTriple S I C P c Q T := fun s σ₀ hs =>
  ⟨wp_ind_eq_one_mono (h s σ₀ hs).1 fun _ _ hq => hq.1, (h s σ₀ hs).2⟩

/-- Forget the time bound of a probabilistic triple. -/
theorem ProbTriple.space {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) : ProbSpaceTriple S I C P c Q D M := fun s σ₀ hs =>
  (h s σ₀ hs).1

namespace ProbTimeTriple

theorem conseq {P P' Q Q' : State w → σ → Prop} {c : Stmt ι w} {T T' : ℝ≥0∞}
    (h : ProbTimeTriple S I C P c Q T) (hP : ∀ s st, P' s st → P s st)
    (hQ : ∀ s st, Q s st → Q' s st) (hT : T ≤ T') : ProbTimeTriple S I C P' c Q' T' := by
  intro s σ₀ hs
  obtain ⟨ha, ht⟩ := h s σ₀ (hP s σ₀ hs)
  exact ⟨wp_ind_eq_one_mono ha fun r σ' hq => hQ _ _ hq, ht.trans hT⟩

/-- **Recombination.** A time half and a memory half from the same precondition are one
probabilistic triple, with the conjunction of their postconditions: both good events have mass
one, so their intersection does (`wp_ind_and_eq_one`). -/
theorem and_space {P Q₁ Q₂ : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (hT : ProbTimeTriple S I C P c Q₁ T) (hS : ProbSpaceTriple S I C P c Q₂ D M) :
    ProbTriple S I C P c (fun s st => Q₁ s st ∧ Q₂ s st) T D M := by
  intro s σ₀ hs
  obtain ⟨ha, ht⟩ := hT s σ₀ hs
  refine ⟨?_, ht⟩
  exact wp_ind_eq_one_mono (wp_ind_and_eq_one ha (hS s σ₀ hs))
    fun _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-- Recombination when the two halves share a postcondition. -/
theorem and_space' {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (hT : ProbTimeTriple S I C P c Q T) (hS : ProbSpaceTriple S I C P c Q D M) :
    ProbTriple S I C P c Q T D M :=
  (hT.and_space hS).conseq (fun _ _ h => h) (fun _ _ h => h.1) le_rfl le_rfl le_rfl

/-- **Bridge from deterministic reasoning.** A query-free `TimeTriple` is a time half under
every implementation, with any hidden-state invariant `R` framed: the run on the empty
transcript is the only one, with weight one (`wp_of_exec_nil`). -/
theorem of_timeTriple {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ}
    (h : TimeTriple S C P c Q T) (R : σ → Prop) :
    ProbTimeTriple S I C (fun s st => P s ∧ R st) c (fun s st => Q s ∧ R st) T := by
  intro s σ₀ ⟨hp, hr⟩
  obtain ⟨s', t, d, p, he, hq, ht⟩ := h s hp
  refine ⟨?_, ?_⟩
  · rw [wp_of_exec_nil (r := (s', t, d, p)) he]
    simp [hq, hr]
  · rw [wp_of_exec_nil (r := (s', t, d, p)) he]
    exact_mod_cast ht

end ProbTimeTriple

namespace ProbSpaceTriple

theorem conseq {P P' Q Q' : State w → σ → Prop} {c : Stmt ι w} {D D' M M' : ℤ}
    (h : ProbSpaceTriple S I C P c Q D M) (hP : ∀ s st, P' s st → P s st)
    (hQ : ∀ s st, Q s st → Q' s st) (hD : D ≤ D') (hM : M ≤ M') :
    ProbSpaceTriple S I C P' c Q' D' M' := fun s σ₀ hs =>
  wp_ind_eq_one_mono (h s σ₀ (hP s σ₀ hs))
    fun _ _ hq => ⟨hQ _ _ hq.1, hq.2.1.trans hD, hq.2.2.trans hM⟩

/-- **Bridge from deterministic reasoning.** A query-free `SpaceTriple` is a memory half under
every implementation, with any hidden-state invariant `R` framed. -/
theorem of_spaceTriple {P Q : State w → Prop} {c : Stmt ι w} {D M : ℤ}
    (h : SpaceTriple S C P c Q D M) (R : σ → Prop) :
    ProbSpaceTriple S I C (fun s st => P s ∧ R st) c (fun s st => Q s ∧ R st) D M := by
  intro s σ₀ ⟨hp, hr⟩
  obtain ⟨s', t, d, p, he, hq, hd, hm⟩ := h s hp
  rw [wp_of_exec_nil (r := (s', t, d, p)) he]
  simp [hq, hr, hd, hm]

end ProbSpaceTriple

end halves

/-! ## Specifications -/

/-- **What a program must do and what it may cost**, as the verifier states it. One interface
`S`, implementation `I` (with hidden state `σ`), cost model `C`, input type, precondition and
postcondition serve every selected bound, so the bounds are about the same executions under
the same law. Pre- and postconditions may read the hidden oracle state.

The time bound is on the expected running time (`ProbTimeTriple`). The memory bound is on
buffer growth relative to the initial state, net then peak, almost surely
(`ProbSpaceTriple`); it does not count registers, and an oracle implementation's hidden state
is outside it. A deterministic program is specified with the implementation it runs against:
`Impl.empty` for query-free code, or a fixed tape (`(tapeD tape).toImpl`) for one that
draws. -/
structure Spec (ι : Type) (w : ℕ) where
  /-- The oracle interface. -/
  S : OSpec ι
  /-- The cost model. -/
  C : CostModel
  /-- The oracles' hidden state. -/
  σ : Type
  /-- The oracles' implementation. -/
  I : Impl ι σ w
  /-- The inputs the bounds are stated for. -/
  Input : Type
  /-- The precondition, on the machine and hidden state, for each input. -/
  Pre : Input → State w → σ → Prop
  /-- The postcondition, on the machine and hidden state, for each input. -/
  Post : Input → State w → σ → Prop
  /-- The expected-time bound for each input, if claimed. -/
  time : Option (Input → ℝ≥0∞) := none
  /-- The net and peak buffer-growth bounds for each input, if claimed. -/
  space : Option (Input → ℤ × ℤ) := none

namespace Spec

/-- `c` meets every bound `Sp` selects, for every input. With neither selected it says
nothing (not even termination). -/
def Holds (Sp : Spec ι w) (c : Stmt ι w) : Prop :=
  ∀ i, (∀ T ∈ Sp.time, ProbTimeTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (T i)) ∧
    (∀ B ∈ Sp.space,
      ProbSpaceTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (B i).1 (B i).2)

variable {Sp : Spec ι w} {c : Stmt ι w}

/-- The selected time bound. -/
theorem Holds.time {T : Sp.Input → ℝ≥0∞} (h : Sp.Holds c) (hT : Sp.time = some T)
    (i : Sp.Input) : ProbTimeTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (T i) :=
  (h i).1 T (by simp [hT])

/-- The selected memory bound. -/
theorem Holds.space {B : Sp.Input → ℤ × ℤ} (h : Sp.Holds c) (hB : Sp.space = some B)
    (i : Sp.Input) :
    ProbSpaceTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (B i).1 (B i).2 :=
  (h i).2 B (by simp [hB])

/-- **With both bounds selected, they hold of the same executions**: one `ProbTriple`. -/
theorem Holds.probTriple {T : Sp.Input → ℝ≥0∞} {B : Sp.Input → ℤ × ℤ} (h : Sp.Holds c)
    (hT : Sp.time = some T) (hB : Sp.space = some B) (i : Sp.Input) :
    ProbTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (T i) (B i).1 (B i).2 :=
  (h.time hT i).and_space' (h.space hB i)

/-- Establish `Spec.Holds` from the two halves, proved separately. -/
theorem Holds.intro
    (hT : ∀ T ∈ Sp.time, ∀ i, ProbTimeTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (T i))
    (hB : ∀ B ∈ Sp.space, ∀ i,
      ProbSpaceTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (B i).1 (B i).2) :
    Sp.Holds c :=
  fun i => ⟨fun T h => hT T h i, fun B h => hB B h i⟩

/-- Establish `Spec.Holds` from one probabilistic triple per input that meets both selected
bounds. -/
theorem Holds.of_probTriple {T : Sp.Input → ℝ≥0∞} {B : Sp.Input → ℤ × ℤ}
    (hT : Sp.time = some T) (hB : Sp.space = some B)
    (h : ∀ i, ProbTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (T i) (B i).1 (B i).2) :
    Sp.Holds c :=
  Holds.intro (fun T' hT' i => by simp [hT] at hT'; subst hT'; exact (h i).time)
    (fun B' hB' i => by simp [hB] at hB'; subst hB'; exact (h i).space)

end Spec

/-- **A runtime claim.** The program `c` meets `Sp`. `c` may be the output of any computation,
however expensive; `ConcreteRuntime` (in `CaliperConcrete`) adds that its tree has a given
digest, which forces the build to compute it. -/
def Runtime (Sp : Spec ι w) (c : Stmt ι w) : Prop := Sp.Holds c

end Caliper
