import CaliperOracle.Logic

/-!
# Lifting and transfer (R5)

Reusing a specification proved against a small oracle world inside a bigger one (design of
record `docs/design/oracles.md` §5, graft G4).

* **Embeddings.** `Embed S I S' J` says that the world `(S, I)` is a sub-oracle of
  `(S', J)`. It has an injective port map `e`, with matching arities (`spec`, by `rfl` for
  sums), and a lens `get`/`put` onto the part of `J`'s hidden state that `I` sees, with
  the three lens laws. The step law says that a call to a port `e o` of `J` is a call to
  `o` of `I` on the viewed part, with the rest of `J`'s state left alone. Embeddings
  compose (`Embed.trans`). The basic ones are `refl`, the injections into a side-by-side
  world (`inl`, `inr`), restriction along a port map (`comap`), and the empty world
  (`ofEmpty`, for oracle-free code).
* **Weights.** `Embed.trace_map`: the big implementation's weight on a renamed transcript
  is the small implementation's weight on the viewed state, pushed through `put`.
* **The functional.** `wp_embed`: the expectation of a renamed program in the big world
  is the expectation of the original program in the small world, against the restricted
  interface and the *restricted price table* `C'.comap E.e`. The observable sees the
  renamed transcript and the final big state `E.put st a'`.
* **Transfer.** `ProbTriple.lift` keeps `T`, `D`, `M` unchanged. The pre- and
  postconditions are read through the lens, and any invariant `R` of the big state that
  `put` preserves is framed. `ProbTriple.lift_frame` is the case "the rest of the oracle
  state is untouched" (`Embed.Frame`). `ProbTriple.frame_inl` and `frame_inr` are the
  side-by-side cases. `ProbTripleE.lift`, `Triple.lift` and `TripleD.lift` are the
  analogues for the other judgments, and `ProbTriple.mapO_iff` is exact transfer along a
  port renaming.
* **Data refinement.** `ProbTriple.abstract` changes the implementation along a state
  abstraction `π` whose pushforward is the abstract implementation, step by step. It
  covers a counting sampler versus a stateless one, or a cursor versus no cursor. As
  §9/G11 notes, it does *not* cover eager versus lazy random oracles.

**Prices.** A subroutine is proved for every table `C : OCost ι` (Caliper's convention),
with its bound written in terms of `C.query o`. At the lift it is used at `C'.comap E.e`.
`OCost.comap` is a structure update, so `(C'.comap Sum.inl).query o` *is*
`C'.query (.inl o)` by `rfl`, and the lifted bound needs no rewriting (see the examples at
the end of this file).
-/

open scoped ENNReal

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι κ μ σ ρ ν : Type} {w : ℕ}

/-! ## Two summation lemmas -/

/-- Summing against an indicator of a point evaluates at that point. -/
theorem tsum_ind_eq_mul {α : Type} (x : α) (g : α → ℝ≥0∞) :
    ∑' y, ind (y = x) * g y = g x := by
  rw [tsum_eq_single x]
  · rw [ind_true rfl, one_mul]
  · intro y hy
    rw [ind_false hy, zero_mul]

/-- The pushforward of an answer distribution along a map of the hidden state, at a
proper answer: the mass of the fibre. -/
theorem pmf_map_some_snd (p : PMF (Option (List (Word w) × σ))) (g : σ → ρ)
    (a : List (Word w)) (b : ρ) :
    (p.map (Option.map fun x => (x.1, g x.2))) (some (a, b)) =
      ∑' a₁, p (some (a, a₁)) * ind (b = g a₁) := by
  classical
  rw [PMF.map_apply, ← (Option.some_injective (List (Word w) × σ)).tsum_eq]
  · rw [tsum_prod']
    rw [tsum_eq_single a]
    · congr 1; funext a₁
      by_cases h : b = g a₁
      · simp [h]
      · simp [h]
    · intro a' ha'
      refine tsum_eq_zero_iff.mpr fun a₁ => ?_
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      rw [ite_eq_right]
      exact fun h => absurd h.1.symm ha'
  · intro z hz
    cases z with
    | none => exact absurd (by simp) hz
    | some x => exact ⟨x, rfl⟩

/-! ## Embeddings -/

/-- **A sub-oracle view** (G4). The world `(S, I)` sits inside `(S', J)`:
* `e` is an injective port map whose arities match (`spec`, `rfl` for sums);
* `get`/`put` is a lawful lens onto the part of `J`'s hidden state that `I` sees;
* the step law: a call to `e o` in `J` is a call to `o` in `I` on the viewed state, with
  the result written back by `put` and everything outside the view unchanged.

Joint worlds (an adversary sharing the random oracle's table, say) are embeddings too: a
lens onto the shared component, with the step law for the ports that act on it. -/
structure Embed (S : OSpec ι) (I : Impl ι σ w) (S' : OSpec κ) (J : Impl κ ρ w) where
  /-- The port map. -/
  e : ι → κ
  /-- Distinct small ports are distinct big ports. -/
  inj : Function.Injective e
  /-- The interfaces agree along `e`. -/
  spec : S'.comap e = S
  /-- The viewed part of the big hidden state. -/
  get : ρ → σ
  /-- Overwrite the viewed part. -/
  put : ρ → σ → ρ
  get_put : ∀ st a, get (put st a) = a
  put_get : ∀ st, put st (get st) = st
  put_put : ∀ st a b, put (put st a) b = put st b
  /-- A call through `e` is a call of the small implementation on the view. -/
  step : ∀ o x st, J (e o) x st =
    (I o x (get st)).map (Option.map fun p => (p.1, put st p.2))

/-- The implementation of the empty interface (no ports, trivial hidden state). -/
def Impl.empty : Impl Empty Unit w := fun o => o.elim

namespace Embed

variable {S : OSpec ι} {I : Impl ι σ w} {S' : OSpec κ} {J : Impl κ ρ w}

/-- `st` agrees with `st₀` outside the view. -/
def Frame (E : Embed S I S' J) (st₀ st : ρ) : Prop := E.put st (E.get st₀) = st₀

theorem put_injective (E : Embed S I S' J) (st : ρ) : Function.Injective (E.put st) :=
  fun a b h => by rw [← E.get_put st a, h, E.get_put]

theorem Frame.rfl' (E : Embed S I S' J) (st : ρ) : E.Frame st st := E.put_get st

/-- Writing through the view keeps the outside of the state framed. -/
theorem Frame.put {E : Embed S I S' J} {st₀ st : ρ} (h : E.Frame st₀ st) (a : σ) :
    E.Frame st₀ (E.put st a) := by
  unfold Frame
  rw [E.put_put]
  exact h

/-- The identity embedding. -/
def refl (S : OSpec ι) (I : Impl ι σ w) : Embed S I S I where
  e := id
  inj := Function.injective_id
  spec := rfl
  get := id
  put := fun _ a => a
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl
  step := fun o x st => by
    have : (Option.map fun p : List (Word w) × σ => (p.1, p.2)) = id := by
      funext z; cases z <;> rfl
    simp only [id, this, PMF.map_id]

/-- Restriction along an injective port map: the program sees the ports in the image of
`e`, and the whole hidden state. -/
def comap (S' : OSpec κ) (J : Impl κ ρ w) {e : ι → κ} (he : Function.Injective e) :
    Embed (S'.comap e) (J.comap e) S' J where
  e := e
  inj := he
  spec := rfl
  get := id
  put := fun _ a => a
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl
  step := fun o x st => by
    have : (Option.map fun p : List (Word w) × ρ => (p.1, p.2)) = id := by
      funext z; cases z <;> rfl
    simp only [id, Impl.comap, this, PMF.map_id]

/-- The left world inside a side-by-side world. -/
def inl {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w) (J : Impl κ ρ w) :
    Embed S₁ I (S₁.sum S₂) (I.sum J) where
  e := Sum.inl
  inj := Sum.inl_injective
  spec := rfl
  get := Prod.fst
  put := fun st a => (a, st.2)
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl
  step := fun _ _ _ => rfl

/-- The right world inside a side-by-side world. -/
def inr {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w) (J : Impl κ ρ w) :
    Embed S₂ J (S₁.sum S₂) (I.sum J) where
  e := Sum.inr
  inj := Sum.inr_injective
  spec := rfl
  get := Prod.snd
  put := fun st b => (st.1, b)
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl
  step := fun _ _ _ => rfl

/-- Embeddings compose: a tape-only subroutine lifts to `Tape ⊕ RO`, and from there into
`(Tape ⊕ RO) ⊕ Adv`, as one embedding. The lens is the composite lens. -/
def trans {S₁ : OSpec ι} {I₁ : Impl ι σ w} {S₂ : OSpec κ} {I₂ : Impl κ ρ w}
    {S₃ : OSpec μ} {I₃ : Impl μ ν w} (E₁ : Embed S₁ I₁ S₂ I₂) (E₂ : Embed S₂ I₂ S₃ I₃) :
    Embed S₁ I₁ S₃ I₃ where
  e := E₂.e ∘ E₁.e
  inj := E₂.inj.comp E₁.inj
  spec := by rw [← OSpec.comap_comap, E₂.spec, E₁.spec]
  get := E₁.get ∘ E₂.get
  put := fun st a => E₂.put st (E₁.put (E₂.get st) a)
  get_put := fun st a => by simp only [Function.comp, E₂.get_put, E₁.get_put]
  put_get := fun st => by simp only [Function.comp, E₁.put_get, E₂.put_get]
  put_put := fun st a b => by simp only [E₂.get_put, E₁.put_put, E₂.put_put]
  step := fun o x st => by
    show I₃ (E₂.e (E₁.e o)) x st = _
    rw [E₂.step, E₁.step, PMF.map_comp]
    congr 1
    funext z
    cases z <;> rfl

/-- Oracle-free code: the empty world sits inside every world. -/
def ofEmpty {S' : OSpec κ} (J : Impl κ ρ w) : Embed OSpec.empty (Impl.empty (w := w)) S' J where
  e := Empty.elim
  inj := fun o => o.elim
  spec := by
    cases S'
    simp only [OSpec.comap, OSpec.empty]
    congr 1 <;> funext o <;> exact o.elim
  get := fun _ => ()
  put := fun st _ => st
  get_put := fun _ _ => rfl
  put_get := fun _ => rfl
  put_put := fun _ _ _ => rfl
  step := fun o => o.elim

@[simp] theorem refl_e (S : OSpec ι) (I : Impl ι σ w) : (refl S I).e = id := rfl
@[simp] theorem inl_e {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w) (J : Impl κ ρ w) :
    (inl (S₁ := S₁) (S₂ := S₂) I J).e = Sum.inl := rfl
@[simp] theorem inr_e {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w) (J : Impl κ ρ w) :
    (inr (S₁ := S₁) (S₂ := S₂) I J).e = Sum.inr := rfl
@[simp] theorem trans_e {S₁ : OSpec ι} {I₁ : Impl ι σ w} {S₂ : OSpec κ} {I₂ : Impl κ ρ w}
    {S₃ : OSpec μ} {I₃ : Impl μ ν w} (E₁ : Embed S₁ I₁ S₂ I₂) (E₂ : Embed S₂ I₂ S₃ I₃) :
    (E₁.trans E₂).e = E₂.e ∘ E₁.e := rfl

/-- For the left injection, framing means the right state is unchanged. -/
theorem inl_frame {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w) (J : Impl κ ρ w)
    (st₀ st : σ × ρ) : (inl (S₁ := S₁) (S₂ := S₂) I J).Frame st₀ st ↔ st.2 = st₀.2 := by
  simp only [Frame, inl, Prod.ext_iff, true_and]

/-- For the right injection, framing means the left state is unchanged. -/
theorem inr_frame {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w) (J : Impl κ ρ w)
    (st₀ st : σ × ρ) : (inr (S₁ := S₁) (S₂ := S₂) I J).Frame st₀ st ↔ st.1 = st₀.1 := by
  simp only [Frame, inr, Prod.ext_iff, and_true]

/-! ### Weights through an embedding -/

/-- **Weights through an embedding.** The big implementation's weight on a renamed
transcript is the small implementation's weight from the viewed state, written back by
`put`. By induction on the transcript, with the step law and the lens laws. -/
theorem trace_map (E : Embed S I S' J) (st : ρ) (τ : Transcript ι w) (st' : ρ) :
    trace J st (τ.map (Query.map E.e)) st' =
      ∑' a', trace I (E.get st) τ a' * ind (st' = E.put st a') := by
  classical
  induction τ generalizing st with
  | nil =>
    simp only [List.map_nil, trace_nil, ite_mul, one_mul, zero_mul]
    rw [tsum_ite_eq, E.put_get]
    by_cases h : st' = st
    · rw [ind_true h]; simp [h]
    · rw [ind_false h]; simp [h]
  | cons q τ ih =>
    rw [List.map_cons, trace_cons]
    simp only [Query.map_o, Query.map_arg, Query.map_ans, E.step, pmf_map_some_snd]
    calc ∑' st₁, (∑' a₁, I q.o q.arg (E.get st) (some (q.ans, a₁)) * ind (st₁ = E.put st a₁)) *
            trace J st₁ (τ.map (Query.map E.e)) st'
        = ∑' a₁, I q.o q.arg (E.get st) (some (q.ans, a₁)) *
            trace J (E.put st a₁) (τ.map (Query.map E.e)) st' := by
          simp_rw [← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          congr 1; funext a₁
          simp_rw [mul_assoc]
          rw [ENNReal.tsum_mul_left, tsum_ind_eq_mul]
      _ = ∑' a₁, I q.o q.arg (E.get st) (some (q.ans, a₁)) *
            ∑' a', trace I a₁ τ a' * ind (st' = E.put st a') := by
          congr 1; funext a₁
          rw [ih, E.get_put]
          simp_rw [E.put_put]
      _ = ∑' a', trace I (E.get st) (q :: τ) a' * ind (st' = E.put st a') := by
          simp only [trace_cons]
          symm
          calc ∑' a', (∑' a₁, I q.o q.arg (E.get st) (some (q.ans, a₁)) * trace I a₁ τ a') *
                  ind (st' = E.put st a')
              = ∑' a', ∑' a₁, I q.o q.arg (E.get st) (some (q.ans, a₁)) * trace I a₁ τ a' *
                  ind (st' = E.put st a') := by
                congr 1; funext a'; rw [ENNReal.tsum_mul_right]
            _ = ∑' a₁, ∑' a', I q.o q.arg (E.get st) (some (q.ans, a₁)) * trace I a₁ τ a' *
                  ind (st' = E.put st a') := tsum_comm
            _ = _ := by
                congr 1; funext a₁
                rw [← ENNReal.tsum_mul_left]
                congr 1; funext a'
                rw [mul_assoc]

end Embed

/-! ## Renaming, the functional, and transfer -/

section transfer

variable {S : OSpec ι} {I : Impl ι σ w} {S' : OSpec κ} {J : Impl κ ρ w} {C' : OCost κ}

/-- The outcome of a renamed transcript of a renamed program is the original outcome,
against the restricted interface and price table. -/
theorem res_mapO {e : ι → κ} (he : Function.Injective e) (c : Stmt ι w) (s : State w)
    (τ : Transcript ι w) :
    res S' C' (c.mapO e) s (τ.map (Query.map e)) = res (S'.comap e) (C'.comap e) c s τ := by
  cases h : res (S'.comap e) (C'.comap e) c s τ with
  | some r => exact res_eq_some_iff.mpr ((res_eq_some_iff.mp h).mapO e)
  | none =>
    refine res_eq_none_iff'.mpr fun s' t d p he' => ?_
    obtain ⟨τ₀, hτ, he₀⟩ := he'.of_mapO e
    have : τ = τ₀ := (List.map_injective_iff.mpr (Query.map_injective he)) hτ
    subst this
    exact res_eq_none_iff'.mp h _ _ _ _ he₀

/-- The terminating transcripts of a renamed program are renamed transcripts, so the
expectation is a sum over the small program's transcripts. -/
theorem wpT_mapO_eq_tsum {e : ι → κ} (he : Function.Injective e) (c : Stmt ι w)
    (s : State w) (st : ρ) (f : Transcript κ w → Outcome w → ρ → ℝ≥0∞) :
    wpT S' J C' (c.mapO e) s st f =
      ∑' τ, ∑' st', trace J st (τ.map (Query.map e)) st' *
        ev (res (S'.comap e) (C'.comap e) c s τ) (fun r => f (τ.map (Query.map e)) r st') := by
  unfold wpT
  have hinj : Function.Injective (List.map (Query.map (w := w) e)) :=
    List.map_injective_iff.mpr (Query.map_injective he)
  rw [← hinj.tsum_eq]
  · congr 1; funext τ; congr 1; funext st'
    rw [res_mapO he]
  · intro τ' hτ'
    cases hr : res S' C' (c.mapO e) s τ' with
    | none => exact absurd (by simp [hr, ev]) hτ'
    | some r =>
      obtain ⟨τ, rfl, -⟩ := (res_eq_some_iff.mp hr).of_mapO e
      exact ⟨τ, rfl⟩

/-- **The functional through an embedding.** Running the renamed program in the big world
is running the original in the small world, from the viewed state, against the restricted
price table, with the final big state rebuilt by `put`. The observable sees the renamed
transcript. -/
theorem wp_embed (E : Embed S I S' J) (c : Stmt ι w) (s : State w) (st : ρ)
    (f : Transcript κ w → Outcome w → ρ → ℝ≥0∞) :
    wpT S' J C' (c.mapO E.e) s st f =
      wpT S I (C'.comap E.e) c s (E.get st)
        (fun τ r a' => f (τ.map (Query.map E.e)) r (E.put st a')) := by
  rw [wpT_mapO_eq_tsum E.inj, E.spec]
  unfold wpT
  congr 1; funext τ
  simp_rw [E.trace_map, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  congr 1; funext a'
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left, tsum_ind_eq_mul]

/-- `wp_embed` for transcript-blind observables. -/
theorem wp_embed' (E : Embed S I S' J) (c : Stmt ι w) (s : State w) (st : ρ)
    (f : Outcome w → ρ → ℝ≥0∞) :
    wp S' J C' (c.mapO E.e) s st f =
      wp S I (C'.comap E.e) c s (E.get st) (fun r a' => f r (E.put st a')) :=
  wp_embed E c s st (fun _ r st' => f r st')

/-- **Exact transfer along a port renaming**: the renamed program in the big world is the
original against the restricted interface, implementation and price table. -/
theorem wpT_mapO {e : ι → κ} (he : Function.Injective e) (c : Stmt ι w) (s : State w)
    (st : ρ) (f : Transcript κ w → Outcome w → ρ → ℝ≥0∞) :
    wpT S' J C' (c.mapO e) s st f =
      wpT (S'.comap e) (J.comap e) (C'.comap e) c s st
        (fun τ r st' => f (τ.map (Query.map e)) r st') :=
  wp_embed (Embed.comap S' J he) c s st f

/-- **Transfer of an expectation triple.** Pre- and post-expectations are read through
the lens; any invariant `R` of the big state that writing through the view preserves is
framed. -/
theorem ProbTripleE.lift (E : Embed S I S' J) {R : ρ → Prop}
    (hR : ∀ st a, R st → R (E.put st a)) {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T G : State w → σ → ℝ≥0∞} {D M : ℤ}
    (h : ProbTripleE S I (C'.comap E.e) P c Q T G D M) :
    ProbTripleE S' J C' (fun s st => P s (E.get st) ∧ R st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ R st) (fun s st => T s (E.get st))
      (fun s st => G s (E.get st)) D M := by
  rintro s st ⟨hp, hr⟩
  obtain ⟨h1, h2⟩ := h s (E.get st) hp
  refine ⟨?_, ?_⟩
  · rw [wp, wp_embed, ← h1, wp]
    congr 1; funext τ r a'
    simp only [E.get_put, hR st a' hr, and_true]
  · rw [wp, wp_embed]
    simp only [E.get_put]
    exact h2

/-- **THE transfer theorem (R5).** A specification proved in the small world, at the
restricted price table, holds for the renamed program in the big world with the same
`T`, `D`, `M`. Pre- and postconditions are read through the lens; any invariant `R` of the
big state preserved by `put` (the rest of the oracle state, say) is framed. -/
theorem ProbTriple.lift (E : Embed S I S' J) {R : ρ → Prop}
    (hR : ∀ st a, R st → R (E.put st a)) {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I (C'.comap E.e) P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st) ∧ R st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ R st) T D M :=
  ProbTripleE.iff_probTriple.mp ((ProbTripleE.iff_probTriple.mpr h).lift E hR)

/-- Transfer with the outside of the view framed: the parts of the big state that the
subroutine cannot see end as they started. -/
theorem ProbTriple.lift_frame (E : Embed S I S' J) (st₀ : ρ) {P Q : State w → σ → Prop}
    {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I (C'.comap E.e) P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st) ∧ E.Frame st₀ st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ E.Frame st₀ st) T D M :=
  h.lift E fun _ a hf => hf.put a

/-- Transfer without a frame. -/
theorem ProbTriple.lift' (E : Embed S I S' J) {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S I (C'.comap E.e) P c Q T D M) :
    ProbTriple S' J C' (fun s st => P s (E.get st)) (c.mapO E.e)
      (fun s st => Q s (E.get st)) T D M :=
  (h.lift E (R := fun _ => True) fun _ _ _ => trivial).conseq
    (fun _ _ hp => ⟨hp, trivial⟩) (fun _ _ hq => hq.1) le_rfl le_rfl le_rfl

/-- **Exact transfer along a port renaming.** -/
theorem ProbTriple.mapO_iff {I : Impl κ σ w} {e : ι → κ} (he : Function.Injective e)
    {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ} :
    ProbTriple S' I C' P (c.mapO e) Q T D M ↔
      ProbTriple (S'.comap e) (I.comap e) (C'.comap e) P c Q T D M := by
  simp only [ProbTriple, wp, wpT_mapO he]

/-- A deterministic specification transfers along any renaming whose interface matches:
the transcript stays empty. -/
theorem Triple.lift {S : OSpec ι} {e : ι → κ} (hS : S'.comap e = S)
    {P Q : State w → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : Triple S (C'.comap e) P c Q T D M) : Triple S' C' P (c.mapO e) Q T D M := by
  subst hS
  intro s hs
  obtain ⟨s', t, d, p, he, hq, ht, hd, hm⟩ := h s hs
  exact ⟨s', t, d, p, he.mapO e, hq, ht, hd, hm⟩

/-- Transfer of a triple against a deterministic implementation. The produced transcript,
renamed, has weight one in the big world (`Embed.trace_map` and the 0/1 law). -/
theorem TripleD.lift {H : DImpl ι σ w} {H' : DImpl κ ρ w}
    (E : Embed S H.toImpl S' H'.toImpl) {R : ρ → Prop}
    (hR : ∀ st a, R st → R (E.put st a)) {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℕ} {D M : ℤ} (h : TripleD S (C'.comap E.e) H P c Q T D M) :
    TripleD S' C' H' (fun s st => P s (E.get st) ∧ R st) (c.mapO E.e)
      (fun s st => Q s (E.get st) ∧ R st) T D M := by
  rintro s st ⟨hp, hr⟩
  obtain ⟨τ, s', a', t, d, p, he, htr, hq, ht, hd, hm⟩ := h s (E.get st) hp
  refine ⟨τ.map (Query.map E.e), s', E.put st a', t, d, p, ?_, ?_,
    ⟨by rwa [E.get_put], hR _ _ hr⟩, ht, hd, hm⟩
  · have key : ∀ {S₀ : OSpec ι}, S'.comap E.e = S₀ →
        Exec S₀ (C'.comap E.e) c s τ s' t d p →
        Exec S' C' (c.mapO E.e) s (τ.map (Query.map E.e)) s' t d p := by
      intro S₀ hS he₀
      subst hS
      exact he₀.mapO E.e
    exact key E.spec he
  · rcases trace_toImpl_eq_zero_or_one H' st (E.put st a') (τ.map (Query.map E.e)) with h0 | h1
    · exfalso
      rw [E.trace_map] at h0
      have := (tsum_eq_zero_iff.mp h0) a'
      rw [htr, ind_true rfl, one_mul] at this
      exact one_ne_zero this
    · exact h1

/-- **The side-by-side frame** (D's `frame_inl`): a specification of the left world holds
for the left-embedded program in the sum world, with any invariant of the right state
framed. -/
theorem ProbTriple.frame_inl {S₁ : OSpec ι} {S₂ : OSpec κ} {I : Impl ι σ w}
    (J : Impl κ ρ w) {C : OCost (ι ⊕ κ)} {P Q : State w → σ → Prop} {c : Stmt ι w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S₁ I (C.comap Sum.inl) P c Q T D M)
    (R : ρ → Prop) :
    ProbTriple (S₁.sum S₂) (I.sum J) C (fun s st => P s st.1 ∧ R st.2) (c.mapO Sum.inl)
      (fun s st => Q s st.1 ∧ R st.2) T D M :=
  h.lift (Embed.inl I J) (R := fun st => R st.2) fun _ _ h => h

/-- The side-by-side frame for the right world. -/
theorem ProbTriple.frame_inr {S₁ : OSpec ι} {S₂ : OSpec κ} (I : Impl ι σ w)
    {J : Impl κ ρ w} {C : OCost (ι ⊕ κ)} {P Q : State w → ρ → Prop} {c : Stmt κ w}
    {T : ℝ≥0∞} {D M : ℤ} (h : ProbTriple S₂ J (C.comap Sum.inr) P c Q T D M)
    (R : σ → Prop) :
    ProbTriple (S₁.sum S₂) (I.sum J) C (fun s st => P s st.2 ∧ R st.1) (c.mapO Sum.inr)
      (fun s st => Q s st.2 ∧ R st.1) T D M :=
  h.lift (Embed.inr I J) (R := fun st => R st.1) fun _ _ h => h

end transfer

/-! ## Data refinement -/

section abstract

variable {S : OSpec ι} {C : OCost ι} {I : Impl ι σ w} {I' : Impl ι ρ w}

/-- Weights through a state abstraction: summing the concrete weights over the fibre of an
abstract final state gives the abstract weight. -/
theorem trace_abstract (π : ρ → σ)
    (hπ : ∀ o x st, (I' o x st).map (Option.map fun p => (p.1, π p.2)) = I o x (π st))
    (τ : Transcript ι w) (st : ρ) (σ₂ : σ) :
    ∑' σ'', trace I' st τ σ'' * ind (σ₂ = π σ'') = trace I (π st) τ σ₂ := by
  classical
  induction τ generalizing st with
  | nil =>
    simp only [trace_nil, ite_mul, one_mul, zero_mul]
    rw [tsum_ite_eq]
    by_cases h : σ₂ = π st
    · rw [ind_true h]; simp [h]
    · rw [ind_false h]; simp [h]
  | cons q τ ih =>
    simp only [trace_cons]
    calc ∑' σ'', (∑' σ₁', I' q.o q.arg st (some (q.ans, σ₁')) * trace I' σ₁' τ σ'') *
            ind (σ₂ = π σ'')
        = ∑' σ₁', I' q.o q.arg st (some (q.ans, σ₁')) * trace I (π σ₁') τ σ₂ := by
          simp_rw [← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          congr 1; funext σ₁'
          simp_rw [mul_assoc]
          rw [ENNReal.tsum_mul_left, ih]
      _ = ∑' σ₁, I q.o q.arg (π st) (some (q.ans, σ₁)) * trace I σ₁ τ σ₂ := by
          simp_rw [← hπ, pmf_map_some_snd, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          congr 1; funext σ₁'
          simp_rw [mul_assoc]
          rw [ENNReal.tsum_mul_left, tsum_ind_eq_mul]

/-- Pushing an expectation through a state abstraction. -/
theorem wpT_abstract (π : ρ → σ)
    (hπ : ∀ o x st, (I' o x st).map (Option.map fun p => (p.1, π p.2)) = I o x (π st))
    (c : Stmt ι w) (s : State w) (st : ρ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I' C c s st (fun τ r σ'' => f τ r (π σ'')) = wpT S I C c s (π st) f := by
  unfold wpT
  congr 1; funext τ
  simp_rw [← trace_abstract π hπ τ st, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  congr 1; funext σ''
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left, tsum_ind_eq_mul]

/-- **Data refinement / changing the implementation (R5).** If the concrete hidden state
abstracts to the abstract one along `π`, and each concrete step pushes forward to the
abstract step, then specifications over the abstract state transfer. Instances: a sampler
that also counts its calls versus the stateless sampler, a tape with a cursor versus
without. Not an instance: eager versus lazy random oracle (G11), whose pointwise
pushforward hypothesis fails. -/
theorem ProbTriple.abstract (π : ρ → σ)
    (hπ : ∀ o x st, (I' o x st).map (Option.map fun p => (p.1, π p.2)) = I o x (π st))
    {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple S I C P c Q T D M) :
    ProbTriple S I' C (fun s st => P s (π st)) c (fun s st => Q s (π st)) T D M := by
  intro s st hp
  obtain ⟨h1, h2⟩ := h s (π st) hp
  refine ⟨?_, ?_⟩
  · rw [wp, wpT_abstract (f := fun _ r σ₂ => ind (Q r.1 σ₂ ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) π hπ]
    exact h1
  · rw [wp, wpT_abstract (f := fun _ r _ => (r.2.1 : ℝ≥0∞)) π hπ]
    exact h2

/-- Data refinement for expectation triples. -/
theorem ProbTripleE.abstract (π : ρ → σ)
    (hπ : ∀ o x st, (I' o x st).map (Option.map fun p => (p.1, π p.2)) = I o x (π st))
    {P Q : State w → σ → Prop} {c : Stmt ι w} {T G : State w → σ → ℝ≥0∞} {D M : ℤ}
    (h : ProbTripleE S I C P c Q T G D M) :
    ProbTripleE S I' C (fun s st => P s (π st)) c (fun s st => Q s (π st))
      (fun s st => T s (π st)) (fun s st => G s (π st)) D M := by
  intro s st hp
  obtain ⟨h1, h2⟩ := h s (π st) hp
  refine ⟨?_, ?_⟩
  · rw [wp, wpT_abstract (f := fun _ r σ₂ => ind (Q r.1 σ₂ ∧ r.2.2.1 ≤ D ∧ r.2.2.2 ≤ M)) π hπ]
    exact h1
  · rw [wp, wpT_abstract (f := fun _ r σ₂ => (r.2.1 : ℝ≥0∞) + G r.1 σ₂) π hπ]
    exact h2

end abstract

/-! ## Prices reduce definitionally at the lift -/

section examples

/-- The restricted table of a left injection prices a port as its image does. -/
example {κ : Type} (C : OCost (TapeOp ⊕ κ)) :
    (C.comap Sum.inl).query .rand = C.query (.inl .rand) := rfl

example {κ : Type} (C : OCost (TapeOp ⊕ κ)) : (C.comap Sum.inl).mov = C.mov := rfl

/-- A tape-world bound stated for every table lifts into a side-by-side world with its
price read off the big table, with no rewriting. -/
example {κ σ ρ : Type} {S₂ : OSpec κ} {I : Impl TapeOp σ w} {J : Impl κ ρ w}
    {P Q : State w → σ → Prop} {c : Stmt TapeOp w}
    (h : ∀ C : OCost TapeOp, ProbTriple tapeSpec I C P c Q (C.query .rand + C.mov) 0 0)
    (C : OCost (TapeOp ⊕ κ)) (R : ρ → Prop) :
    ProbTriple (tapeSpec.sum S₂) (I.sum J) C (fun s st => P s st.1 ∧ R st.2) (c.mapO Sum.inl)
      (fun s st => Q s st.1 ∧ R st.2) (C.query (.inl .rand) + C.mov) 0 0 :=
  (h (C.comap Sum.inl)).frame_inl J R

/-- Two levels deep, through `Embed.trans`: the price is `C.query (.inl (.inl .rand))`. -/
example {κ μ σ ρ ν : Type} {S₂ : OSpec κ} {S₃ : OSpec μ} {I : Impl TapeOp σ w}
    {J : Impl κ ρ w} {K : Impl μ ν w} {P Q : State w → σ → Prop} {c : Stmt TapeOp w}
    (h : ∀ C : OCost TapeOp, ProbTriple tapeSpec I C P c Q (C.query .rand) 0 0)
    (C : OCost ((TapeOp ⊕ κ) ⊕ μ)) :
    ProbTriple ((tapeSpec.sum S₂).sum S₃) ((I.sum J).sum K) C (fun s st => P s st.1.1)
      (c.mapO (Sum.inl ∘ Sum.inl)) (fun s st => Q s st.1.1) (C.query (.inl (.inl .rand))) 0 0 :=
  (h _).lift' ((Embed.inl I J).trans (Embed.inl (I.sum J) K))

/-- Data refinement in use: any tape specification proved against a stateless sampler
holds against the same sampler extended with a call counter. -/
example {I : Impl TapeOp Unit w} {C : OCost TapeOp} {P Q : State w → Prop}
    {c : Stmt TapeOp w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ProbTriple tapeSpec I C (fun s _ => P s) c (fun s _ => Q s) T D M) :
    ProbTriple tapeSpec (fun o x n => (I o x ()).map (Option.map fun p => (p.1, n + 1))) C
      (fun s _ => P s) c (fun s _ => Q s) T D M :=
  ProbTriple.abstract (I := I) (fun (_ : ℕ) => ()) (fun o x n => by
    rw [PMF.map_comp]
    have : (Option.map fun p : List (Word w) × ℕ => (p.1, ())) ∘
        (Option.map fun p : List (Word w) × Unit => (p.1, n + 1)) = id := by
      funext z; cases z <;> rfl
    rw [this, PMF.map_id]) h

end examples

end Caliper.Oracle
