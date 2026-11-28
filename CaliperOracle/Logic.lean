import CaliperOracle.WP

/-!
# Program logic

The judgments of the oracle prototype (design of record `docs/design/oracles.md` §4).

* `Triple S C P c Q T D M`: Caliper's deterministic triple, over the empty transcript. It
  is the judgment of query-free code, the one whose rules port mechanically from
  `Caliper.Triple` (design §11, Phase 1). Only consequence, skip, sequencing and the
  frame rules (`Triple.frame_post`, `frame_reg`, `frame_buf`) are proved here, plus
  `Triple.lift` (Lift.lean); the branching and loop rules (`whileNZ_measure`) are not yet
  ported, so deterministic loops enter through `Triple.of_legacy` (Tape.lean) from old
  code, or through the probabilistic rules of Loop.lean.
* `TripleD S C H P c Q T D M`: a triple against a deterministic stateful implementation
  `H`, the generalization of today's fixed-tape triple `Triple C tape`. Assertions may read
  `H`'s hidden state.
* `ProbTriple S I C P c Q T D M`: against any stateful randomized implementation `I`,
  almost-sure safe termination with postcondition `Q` and memory bounds `D`, `M` (mass one
  on good outcomes, so faults, divergence and aborts are excluded), and expected time at
  most `T`. Nothing is conditioned on termination. Pre- and postconditions may read the
  hidden oracle state (the RO table, a tape cursor), which is how oracle-state facts
  thread through a proof.
* `ProbTripleE`: the expectation-transformer refinement (G6), with a state-dependent
  pre-expectation `T` and post-expectation `G`; `ProbTriple` is its constant case
  (`ProbTripleE.iff_probTriple`).

Rules: consequence, **sequencing** (from the exact `wpT_seq` and Kraft, for every
implementation), branching, one call (`ProbTriple.query`, with the arity premises), skip,
the machine-state frame rules (`ProbTriple.frame_post`, `frame_reg`, `frame_buf`), and the
two bridges from deterministic reasoning, `ProbTriple.of_triple` (any implementation, any
hidden-state invariant framed) and `ProbTriple.of_tripleD`.

**Memory is machine memory.** `D` and `M` bound the program's own buffers. Words an
implementation keeps in its hidden state (an RO table, a store port) are outside them:
a program can park words in an oracle at net and peak `0`. Oracle-held memory is
measured separately, by `Impl.SizeBounded` and the footprint bounds of Count.lean
(`trace_size_le`, `ProbTriple.expected_size_le`); "pure-Caliper" space claims need
growth-0 ports (`ProbTriple.size_le_of_growth_zero`).
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι σ : Type} {w : ℕ} {S : OSpec ι} {C : OCost ι}

/-! ## Deterministic triples -/

/-- The deterministic (query-free) triple: today's `Caliper.Triple` over the empty
transcript. Every Caliper triple of a `RandomFree` program is one of these. -/
def Triple (S : OSpec ι) (C : OCost ι) (P : State w → Prop) (c : Stmt ι w)
    (Q : State w → Prop) (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s, P s → ∃ s' t d p, Exec S C c s [] s' t d p ∧ Q s' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M

namespace Triple

theorem conseq {P P' Q Q' : State w → Prop} {c : Stmt ι w} {T T' : ℕ} {D D' M M' : ℤ}
    (h : Triple S C P c Q T D M) (hP : ∀ s, P' s → P s) (hQ : ∀ s, Q s → Q' s)
    (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') : Triple S C P' c Q' T' D' M' := by
  intro s hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hp⟩ := h s (hP s hs)
  exact ⟨s', t, d, p, he, hQ s' hq, ht.trans hT, hd.trans hD, hp.trans hM⟩

protected theorem skip (P : State w → Prop) : Triple S C P (.skip : Stmt ι w) P 0 0 0 :=
  fun s hs => ⟨s, 0, 0, 0, .skip, hs, le_rfl, le_rfl, le_rfl⟩

/-- Sequential composition, with Caliper's memory arithmetic. -/
protected theorem seq {P R Q : State w → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℕ}
    {D₁ M₁ D₂ M₂ : ℤ} (h₁ : Triple S C P c₁ R T₁ D₁ M₁) (h₂ : Triple S C R c₂ Q T₂ D₂ M₂) :
    Triple S C P (.seq c₁ c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂)) := by
  intro s hs
  obtain ⟨s₁, t₁, d₁, p₁, he₁, hr, ht₁, hd₁, hp₁⟩ := h₁ s hs
  obtain ⟨s₂, t₂, d₂, p₂, he₂, hq, ht₂, hd₂, hp₂⟩ := h₂ s₁ hr
  refine ⟨s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂), ?_, hq, by omega, by omega, by omega⟩
  simpa using Exec.seq he₁ he₂

/-- Frame rule: a machine-state property preserved by every run of `c` survives `c`. -/
theorem frame_post {P Q R : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M)
    (hR : ∀ s τ s' t d p, Exec S C c s τ s' t d p → R s → R s') :
    Triple S C (fun s => P s ∧ R s) c (fun s => Q s ∧ R s) T D M := by
  rintro s ⟨hp, hr⟩
  obtain ⟨s', t, d, p, he, hq, ht, hd, hm⟩ := h s hp
  exact ⟨s', t, d, p, he, ⟨hq, hR _ _ _ _ _ _ he hr⟩, ht, hd, hm⟩

/-- A register the statement never writes keeps its value. -/
theorem frame_reg {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ} {r : Reg}
    {v : Word w} (h : Triple S C P c Q T D M) (hw : ¬ c.Writes r) :
    Triple S C (fun s => P s ∧ s.regs r = v) c (fun s => Q s ∧ s.regs r = v) T D M :=
  h.frame_post fun _ _ _ _ _ _ he hr => (he.frame_reg hw).trans hr

/-- A buffer the statement never touches keeps its contents. -/
theorem frame_buf {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ} {b : BufId}
    {arr : Array (Word w)} (h : Triple S C P c Q T D M) (ht : ¬ c.Touches b) :
    Triple S C (fun s => P s ∧ s.bufs b = arr) c (fun s => Q s ∧ s.bufs b = arr) T D M :=
  h.frame_post fun _ _ _ _ _ _ he hb => (he.frame_buf ht).trans hb

end Triple

/-- A triple against a deterministic stateful implementation: today's fixed-tape
`Caliper.Triple C tape`, with the tape replaced by any `DImpl` and its hidden state visible
to the assertions. The run's transcript must be the one `H` actually produces. -/
def TripleD (S : OSpec ι) (C : OCost ι) (H : DImpl ι σ w) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s st, P s st → ∃ τ s' st' t d p, Exec S C c s τ s' t d p ∧
    trace H.toImpl st τ st' = 1 ∧ Q s' st' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M

namespace TripleD

variable {H : DImpl ι σ w}

theorem conseq {P P' Q Q' : State w → σ → Prop} {c : Stmt ι w} {T T' : ℕ} {D D' M M' : ℤ}
    (h : TripleD S C H P c Q T D M) (hP : ∀ s st, P' s st → P s st)
    (hQ : ∀ s st, Q s st → Q' s st) (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') :
    TripleD S C H P' c Q' T' D' M' := by
  intro s st hs
  obtain ⟨τ, s', st', t, d, p, he, htr, hq, ht, hd, hp⟩ := h s st (hP s st hs)
  exact ⟨τ, s', st', t, d, p, he, htr, hQ s' st' hq, ht.trans hT, hd.trans hD, hp.trans hM⟩

/-- Sequential composition: the replayed transcripts concatenate (`DImpl.replay_append`). -/
protected theorem seq {P R Q : State w → σ → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℕ}
    {D₁ M₁ D₂ M₂ : ℤ} (h₁ : TripleD S C H P c₁ R T₁ D₁ M₁)
    (h₂ : TripleD S C H R c₂ Q T₂ D₂ M₂) :
    TripleD S C H P (.seq c₁ c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂)) := by
  intro s st hs
  obtain ⟨τ₁, s₁, st₁, t₁, d₁, p₁, he₁, htr₁, hr, ht₁, hd₁, hp₁⟩ := h₁ s st hs
  obtain ⟨τ₂, s₂, st₂, t₂, d₂, p₂, he₂, htr₂, hq, ht₂, hd₂, hp₂⟩ := h₂ s₁ st₁ hr
  refine ⟨τ₁ ++ τ₂, s₂, st₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂), Exec.seq he₁ he₂, ?_, hq,
    by omega, by omega, by omega⟩
  rw [trace_toImpl_eq_one_iff] at htr₁ htr₂ ⊢
  rw [DImpl.replay_append, htr₁]
  exact htr₂

/-- A deterministic triple holds against every deterministic implementation, with the
hidden state untouched. -/
theorem of_triple {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) (R : σ → Prop) :
    TripleD S C H (fun s st => P s ∧ R st) c (fun s st => Q s ∧ R st) T D M := by
  rintro s st ⟨hp, hr⟩
  obtain ⟨s', t, d, p, he, hq, ht, hd, hm⟩ := h s hp
  exact ⟨[], s', st, t, d, p, he, trace_nil_self _ _, ⟨hq, hr⟩, ht, hd, hm⟩

end TripleD

/-! ## Probabilistic triples -/

/-- **Almost-sure safe termination, postcondition and memory bounds, and expected time at
most `T`**, against the implementation `I`, from every initial machine and hidden state
satisfying `P` (G11: the initial oracle state is quantified, so keys and functions are
sampled through setup ports or lazily). The first conjunct is mass one on outcomes with
`Q` and the memory bounds, so faults, divergence and oracle aborts have probability zero.
The second bounds the expected running time; nothing is conditioned on termination.

`D` and `M` bound **machine** memory only (the program's buffers). State an implementation
keeps (an RO table, words parked in a store port) is not counted in them; bound it with
`Impl.SizeBounded` and `ProbTriple.expected_size_le` (Count.lean). -/
def ProbTriple (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T : ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ T

/-- **The expectation-transformer triple (G6).** As `ProbTriple`, but the time bound is a
pre-expectation `T` on the initial state, and it covers the running time *plus* a
post-expectation `G` of the final state: `E[time + G(final)] ≤ T(initial)`. This is the
form whose sequencing threads a state-dependent potential, as extractors whose cost depends
on the adversary or oracle state need. -/
def ProbTripleE (S : OSpec ι) (I : Impl ι σ w) (C : OCost ι) (P : State w → σ → Prop)
    (c : Stmt ι w) (Q : State w → σ → Prop) (T G : State w → σ → ℝ≥0∞) (D M : ℤ) : Prop :=
  ∀ s σ₀, P s σ₀ →
    wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) = 1 ∧
    wp S I C c s σ₀ (fun r σ' => (r.2.1 : ℝ≥0∞) + G r.1 σ') ≤ T s σ₀

/-- `ProbTriple` is the constant-pre-expectation, zero-post-expectation case. -/
theorem ProbTripleE.iff_probTriple {I : Impl ι σ w} {P Q : State w → σ → Prop}
    {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} :
    ProbTripleE S I C P c Q (fun _ _ => T) (fun _ _ => 0) D M ↔ ProbTriple S I C P c Q T D M := by
  simp only [ProbTripleE, ProbTriple, add_zero]

section rules

variable {I : Impl ι σ w}

/-- Mass one is preserved by weakening the good event. -/
theorem wp_ind_eq_one_mono {c : Stmt ι w} {s : State w} {σ₀ : σ} {G G' : Outcome w → σ → Prop}
    (h : wp S I C c s σ₀ (fun r σ' => ind (G r σ')) = 1) (hG : ∀ r σ', G r σ' → G' r σ') :
    wp S I C c s σ₀ (fun r σ' => ind (G' r σ')) = 1 :=
  le_antisymm (wp_le_one fun _ _ => ind_le_one _)
    (h ▸ wp_mono fun r σ' => ind_mono (hG r σ'))

/-- The almost-sure half of sequential composition, shared by `ProbTriple.seq` and
`ProbTripleE.seq`. -/
theorem wp_seq_mass {R Q : State w → σ → Prop} {c₁ c₂ : Stmt ι w} {s : State w} {σ₀ : σ}
    {D₁ M₁ D₂ M₂ : ℤ}
    (h₁ : wp S I C c₁ s σ₀ (fun r σ' => ind (R r.1 σ' ∧ r.2.2.1 ≤ D₁ ∧ r.2.2.2 ≤ M₁)) = 1)
    (h₂ : ∀ s σ₀, R s σ₀ →
      wp S I C c₂ s σ₀ (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D₂ ∧ r.2.2.2 ≤ M₂)) = 1) :
    wp S I C (.seq c₁ c₂) s σ₀
      (fun r σ' => ind (Q r.1 σ' ∧ r.2.2.1 ≤ D₁ + D₂ ∧ r.2.2.2 ≤ max M₁ (D₁ + M₂))) = 1 := by
  apply le_antisymm (wp_le_one fun _ _ => ind_le_one _)
  rw [wp_seq, ← h₁]
  apply wp_mono
  intro r₁ σ₁
  by_cases hg : R r₁.1 σ₁ ∧ r₁.2.2.1 ≤ D₁ ∧ r₁.2.2.2 ≤ M₁
  · obtain ⟨hr, hd₁, hp₁⟩ := hg
    rw [ind_true ⟨hr, hd₁, hp₁⟩, ← h₂ r₁.1 σ₁ hr]
    apply wp_mono
    intro r₂ σ₂
    apply ind_mono
    rintro ⟨hq, hd₂, hp₂⟩
    refine ⟨hq, ?_, ?_⟩ <;> simp only [seqOut] <;> omega
  · rw [ind_false hg]; exact zero_le

end rules

namespace ProbTripleE

variable {I : Impl ι σ w}

theorem conseq {P P' Q Q' : State w → σ → Prop} {c : Stmt ι w} {T T' G G' : State w → σ → ℝ≥0∞}
    {D D' M M' : ℤ} (h : ProbTripleE S I C P c Q T G D M) (hP : ∀ s st, P' s st → P s st)
    (hQ : ∀ s st, Q s st → Q' s st) (hT : ∀ s st, P' s st → T s st ≤ T' s st)
    (hG : ∀ s st, G' s st ≤ G s st) (hD : D ≤ D') (hM : M ≤ M') :
    ProbTripleE S I C P' c Q' T' G' D' M' := by
  intro s σ₀ hs
  obtain ⟨ha, ht⟩ := h s σ₀ (hP s σ₀ hs)
  refine ⟨wp_ind_eq_one_mono ha fun r σ' hq => ⟨hQ _ _ hq.1, hq.2.1.trans hD, hq.2.2.trans hM⟩,
    ?_⟩
  calc _ ≤ wp S I C c s σ₀ (fun r σ' => (r.2.1 : ℝ≥0∞) + G r.1 σ') :=
        wp_mono fun r σ' => by gcongr; exact hG _ _
    _ ≤ T s σ₀ := ht
    _ ≤ T' s σ₀ := hT s σ₀ hs

/-- **Sequential composition with a threaded potential.** The first program's
post-expectation is the second's pre-expectation, read at the intermediate state; nothing
is assumed about the implementation. -/
protected theorem seq {P R Q : State w → σ → Prop} {c₁ c₂ : Stmt ι w}
    {T₁ T₂ G : State w → σ → ℝ≥0∞} {D₁ M₁ D₂ M₂ : ℤ}
    (h₁ : ProbTripleE S I C P c₁ R T₁ T₂ D₁ M₁) (h₂ : ProbTripleE S I C R c₂ Q T₂ G D₂ M₂) :
    ProbTripleE S I C P (.seq c₁ c₂) Q T₁ G (D₁ + D₂) (max M₁ (D₁ + M₂)) := by
  classical
  intro s σ₀ hs
  obtain ⟨ha₁, ht₁⟩ := h₁ s σ₀ hs
  let G₁ : Outcome w → σ → Prop := fun r σ' => R r.1 σ' ∧ r.2.2.1 ≤ D₁ ∧ r.2.2.2 ≤ M₁
  have hbad := wp_ind_compl_eq_zero (S := S) (I := I) (C := C) (c := c₁) (s := s) (σ₀ := σ₀)
    (G := G₁) ha₁
  refine ⟨wp_seq_mass ha₁ fun s σ hr => (h₂ s σ hr).1, ?_⟩
  rw [wp_seq]
  calc
    _ ≤ wp S I C c₁ s σ₀ (fun r₁ σ₁ =>
          (r₁.2.1 : ℝ≥0∞) + T₂ r₁.1 σ₁ + ⊤ * ind (¬ G₁ r₁ σ₁)) := by
      apply wp_mono
      intro r₁ σ₁
      simp only [seqOut, Nat.cast_add, add_assoc]
      rw [wp_add]
      gcongr
      · exact wp_const_le _
      · by_cases hg : G₁ r₁ σ₁
        · exact ((h₂ r₁.1 σ₁ hg.1).2).trans le_self_add
        · rw [ind_true hg, mul_one, add_top]
          exact le_top
    _ = wp S I C c₁ s σ₀ (fun r₁ σ₁ => (r₁.2.1 : ℝ≥0∞) + T₂ r₁.1 σ₁) + ⊤ * 0 := by
      rw [wp_add, wp_const_mul, hbad]
    _ ≤ T₁ s σ₀ := by simpa using ht₁

/-- A `ProbTriple` gives an expectation triple whose post-expectation is any constant
`T'`, paid for in the pre-expectation (Kraft: the constant is collected with mass at most
one). -/
theorem of_probTriple {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) (T' : ℝ≥0∞) :
    ProbTripleE S I C P c Q (fun _ _ => T + T') (fun _ _ => T') D M := by
  intro s σ₀ hs
  obtain ⟨ha, ht⟩ := h s σ₀ hs
  refine ⟨ha, ?_⟩
  rw [wp_add]
  exact add_le_add ht (wp_const_le _)

end ProbTripleE

namespace ProbTriple

variable {I : Impl ι σ w}

theorem conseq {P P' Q Q' : State w → σ → Prop} {c : Stmt ι w} {T T' : ℝ≥0∞}
    {D D' M M' : ℤ} (h : ProbTriple S I C P c Q T D M) (hP : ∀ s st, P' s st → P s st)
    (hQ : ∀ s st, Q s st → Q' s st) (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') :
    ProbTriple S I C P' c Q' T' D' M' := by
  intro s σ₀ hs
  obtain ⟨ha, ht⟩ := h s σ₀ (hP s σ₀ hs)
  exact ⟨wp_ind_eq_one_mono ha fun r σ' hq => ⟨hQ _ _ hq.1, hq.2.1.trans hD, hq.2.2.trans hM⟩,
    ht.trans hT⟩

/-- **Sequential composition**, from the exact sequencing law `wpT_seq` and the Kraft
bound: no fresh-tail independence, no conditioning on termination, any implementation.
The intermediate assertion `R` may mention the hidden oracle state, which is how oracle
state threads between subroutines. -/
protected theorem seq {P R Q : State w → σ → Prop} {c₁ c₂ : Stmt ι w} {T₁ T₂ : ℝ≥0∞}
    {D₁ M₁ D₂ M₂ : ℤ}
    (h₁ : ProbTriple S I C P c₁ R T₁ D₁ M₁) (h₂ : ProbTriple S I C R c₂ Q T₂ D₂ M₂) :
    ProbTriple S I C P (.seq c₁ c₂) Q (T₁ + T₂) (D₁ + D₂) (max M₁ (D₁ + M₂)) :=
  ProbTripleE.iff_probTriple.mp
    ((ProbTripleE.of_probTriple h₁ T₂).seq (ProbTripleE.iff_probTriple.mpr h₂))

theorem skip (P : State w → σ → Prop) : ProbTriple S I C P (.skip : Stmt ι w) P 0 0 0 := by
  intro s σ₀ hs
  rw [wp_of_exec_nil (r := (s, 0, 0, 0)) .skip, wp_of_exec_nil (r := (s, 0, 0, 0)) .skip]
  simp [hs]

/-- **Branching**: one branch cost on top of the taken branch's bound. -/
theorem ifNZ {P Q : State w → σ → Prop} {r : Reg} {a b : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (ha : ProbTriple S I C (fun s st => P s st ∧ s.regs r ≠ 0) a Q T D M)
    (hb : ProbTriple S I C (fun s st => P s st ∧ s.regs r = 0) b Q T D M) :
    ProbTriple S I C P (.ifNZ r a b) Q (C.branch + T) D M := by
  intro s σ₀ hs
  by_cases hz : s.regs r = 0
  · obtain ⟨h1, h2⟩ := hb s σ₀ ⟨hs, hz⟩
    rw [wp_ifNZ_false hz, wp_ifNZ_false hz]
    refine ⟨h1, ?_⟩
    simp only [Nat.cast_add]
    rw [wp_add]
    exact add_le_add (wp_const_le _) h2
  · obtain ⟨h1, h2⟩ := ha s σ₀ ⟨hs, hz⟩
    rw [wp_ifNZ_true hz, wp_ifNZ_true hz]
    refine ⟨h1, ?_⟩
    simp only [Nat.cast_add]
    rw [wp_add]
    exact add_le_add (wp_const_le _) h2

/-- **The query rule.** A well-shaped call site (`ha`, `hd`, `hn`); the implementation
answers with a well-shaped answer almost surely (`hloss`); and every answer and successor
state it can produce establishes the postcondition (`hQ`). Oracle state is visible in the
assertions. Cost: the port's price, no memory. -/
protected theorem query {P Q : State w → σ → Prop} {o : ι} {dsts args : List Reg}
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (hloss : ∀ s st, P s st →
      ∑' a, ∑' st', I o (args.map s.regs) st (some (a, st')) * ind (a.length = S.cod o) = 1)
    (hQ : ∀ s st, P s st → ∀ a st', I o (args.map s.regs) st (some (a, st')) ≠ 0 →
      a.length = S.cod o → Q (s.setRegs dsts a) st') :
    ProbTriple S I C P (.query o dsts args) Q (C.query o) 0 0 := by
  classical
  intro s σ₀ hs
  rw [wp_query I s σ₀ ha hd hn, wp_query I s σ₀ ha hd hn]
  constructor
  · rw [← hloss s σ₀ hs]
    congr 1; funext a; congr 1; funext σ'
    by_cases h0 : I o (args.map s.regs) σ₀ (some (a, σ')) = 0
    · simp [h0]
    · by_cases hl : a.length = S.cod o
      · simp [hl, hQ s σ₀ hs a σ' h0 hl]
      · simp [hl]
  · refine le_of_eq ?_
    calc _ = ∑' a, ∑' σ', I o (args.map s.regs) σ₀ (some (a, σ')) * ind (a.length = S.cod o) *
            (C.query o : ℝ≥0∞) := by
          congr 1; funext a; congr 1; funext σ'
          by_cases hl : a.length = S.cod o <;> simp [hl]
      _ = (∑' a, ∑' σ', I o (args.map s.regs) σ₀ (some (a, σ')) * ind (a.length = S.cod o)) *
            (C.query o : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_right]
          congr 1; funext a
          rw [← ENNReal.tsum_mul_right]
      _ = C.query o := by rw [hloss s σ₀ hs, one_mul]

/-- The query rule against a lossless implementation (`Impl.Lossless`). -/
theorem query_of_lossless {P Q : State w → σ → Prop} {o : ι} {dsts args : List Reg}
    (hI : I.Lossless S)
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (hQ : ∀ s st, P s st → ∀ a st', I o (args.map s.regs) st (some (a, st')) ≠ 0 →
      a.length = S.cod o → Q (s.setRegs dsts a) st') :
    ProbTriple S I C P (.query o dsts args) Q (C.query o) 0 0 :=
  ProbTriple.query ha hd hn (fun s st _ => hI o _ st (by simpa using ha)) hQ

/-- **Deterministic-callee reuse** (the analogue of `ProbTriple.of_randomFree`): a
deterministic spec holds under every implementation, with any hidden-state invariant `R`
framed. -/
theorem of_triple {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S C P c Q T D M) (R : σ → Prop) :
    ProbTriple S I C (fun s st => P s ∧ R st) c (fun s st => Q s ∧ R st) T D M := by
  intro s σ₀ ⟨hp, hr⟩
  obtain ⟨s', t, d, p, he, hq, ht, hd, hm⟩ := h s hp
  refine ⟨?_, ?_⟩
  · rw [wp_of_exec_nil (r := (s', t, d, p)) he]
    simp [hq, hr, hd, hm]
  · rw [wp_of_exec_nil (r := (s', t, d, p)) he]
    exact_mod_cast ht

/-- A triple against a deterministic implementation is a probabilistic triple against its
Dirac embedding: the produced transcript has weight one, so by Kraft it is the only
terminating run with positive weight (`wpT_of_trace_eq_one`). -/
theorem of_tripleD {H : DImpl ι σ w} {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ}
    {D M : ℤ} (h : TripleD S C H P c Q T D M) : ProbTriple S H.toImpl C P c Q T D M := by
  intro s st hs
  obtain ⟨τ, s', st', t, d, p, he, htr, hq, ht, hd, hm⟩ := h s st hs
  refine ⟨?_, ?_⟩
  · rw [wp, wpT_of_trace_eq_one (r := (s', t, d, p)) he htr]
    simp [hq, hd, hm]
  · rw [wp, wpT_of_trace_eq_one (r := (s', t, d, p)) he htr]
    exact_mod_cast ht

/-- **Frame rule.** A machine-state property preserved by every run of `c` survives `c`,
whatever the implementation: the good event is changed only on actual runs
(`wpT_congr`). -/
theorem frame_post {P Q : State w → σ → Prop} {R : State w → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I C P c Q T D M)
    (hR : ∀ s τ s' t d p, Exec S C c s τ s' t d p → R s → R s') :
    ProbTriple S I C (fun s st => P s st ∧ R s) c (fun s st => Q s st ∧ R s) T D M := by
  rintro s σ₀ ⟨hp, hr⟩
  obtain ⟨h1, h2⟩ := h s σ₀ hp
  refine ⟨Eq.trans (wpT_congr fun τ r σ' he => ?_) h1, h2⟩
  have hR' : R r.1 := hR _ _ _ _ _ _ he hr
  simp only [hR', and_true]

/-- **Register frame.** A register the statement never writes keeps its value, whatever
the oracle answers. -/
theorem frame_reg {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} {r : Reg}
    {v : Word w} (h : ProbTriple S I C P c Q T D M) (hw : ¬ c.Writes r) :
    ProbTriple S I C (fun s st => P s st ∧ s.regs r = v) c
      (fun s st => Q s st ∧ s.regs r = v) T D M :=
  h.frame_post fun _ _ _ _ _ _ he hr => (he.frame_reg hw).trans hr

/-- **Buffer frame.** A buffer the statement never touches keeps its contents. -/
theorem frame_buf {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    {b : BufId} {arr : Array (Word w)} (h : ProbTriple S I C P c Q T D M)
    (ht : ¬ c.Touches b) :
    ProbTriple S I C (fun s st => P s st ∧ s.bufs b = arr) c
      (fun s st => Q s st ∧ s.bufs b = arr) T D M :=
  h.frame_post fun _ _ _ _ _ _ he hb => (he.frame_buf ht).trans hb

end ProbTriple

/-! ## A sanity check: a counting tape -/

/-- A deterministic tape that always answers `7` and counts its calls. -/
private def sevens : DImpl TapeOp ℕ 8 := fun _ _ n => some ([7], n + 1)

private theorem sevens_lossless : sevens.toImpl.Lossless tapeSpec :=
  DImpl.toImpl_lossless fun _ _ _ _ => ⟨_, _, rfl, rfl⟩

/-- One draw then a copy, through `query`, `of_triple` and `seq`; the post reads the hidden
call counter. -/
example (C : OCost TapeOp) :
    ProbTriple tapeSpec sevens.toImpl C (fun _ n => n = 0) (.seq (Stmt.rand 3) (.mov 4 3))
      (fun s n => s.regs 4 = 7 ∧ n = 1) (C.query .rand + C.mov) 0 0 := by
  have h₁ : ProbTriple tapeSpec sevens.toImpl C (fun _ n => n = 0) (Stmt.rand 3)
      (fun s n => s.regs 3 = 7 ∧ n = 1) (C.query .rand) 0 0 := by
    refine ProbTriple.query_of_lossless sevens_lossless rfl rfl (by decide) ?_
    intro s n hn a n' ha _
    simp only [sevens, DImpl.toImpl, PMF.pure_apply, Option.some.injEq, Prod.mk.injEq] at ha
    split at ha
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      simp [hn]
    · exact absurd rfl ha
  have h₂ : Triple tapeSpec C (fun s => s.regs 3 = 7) (.mov 4 3 : Stmt TapeOp 8)
      (fun s => s.regs 4 = 7) C.mov 0 0 :=
    fun s hs => ⟨_, _, _, _, .mov, by simpa using hs, le_rfl, le_rfl, le_rfl⟩
  have h := h₁.seq (ProbTriple.of_triple (I := sevens.toImpl) h₂ (· = 1))
  exact h.conseq (fun _ _ h => h) (fun _ _ h => h) le_rfl (by simp) (by simp)

end Caliper.Oracle
