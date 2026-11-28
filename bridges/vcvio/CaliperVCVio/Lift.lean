import CaliperVCVio.Word

/-!
# Lifting: `Embed` and `Stmt.mapO` vs `SubSpec` and `liftComp`

* **Port part.** Restricting an interface along a port map is a *lawful* VCVio `SubSpec` with
  identity answers (`comapSubSpec`, `comapLawfulSubSpec`); the summands of a sum interface are
  `SubSpec`s (`inlSubSpec`, `inrSubSpec`). `Stmt.mapO` is `liftComp` (`denote_mapO`).
  VCVio's `SubSpec` is strictly more general (answer translation); in Caliper that generality is
  a linked wrapper program, charged for its work (`Link.lean`).
* **State part.** Caliper's `Embed.get/put` lens is VCVio's handler-side state machinery:
  `Embed.toRaw_step` says the big implementation restricted along the `SubSpec` is the small one
  acting through the lens. `Impl.sum` is VCVio's `parallelStateT`, reindexed from
  `S₁.toSpec + S₂.toSpec` to `(S₁.sum S₂).toSpec` (`sumWords`, `ofHandler_sumWords`).
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ ρ : Type} {w : ℕ}

/-! ## Interfaces as sub-specs -/

/-- Restriction of an interface along a port map is a VCVio `SubSpec`: forward on the port,
identity on the words (arity is preserved by `comap`, definitionally). -/
@[reducible] def comapSubSpec (S' : OSpec κ) (e : ι → κ) :
    (S'.comap e).toSpec w ⊂ₒ S'.toSpec w where
  monadLift q := ⟨⟨e q.input.1, q.input.2⟩, q.cont⟩
  onQuery q := ⟨e q.1, q.2⟩
  onResponse _ := id

theorem comapLawfulSubSpec (S' : OSpec κ) (e : ι → κ) :
    letI := comapSubSpec (w := w) S' e
    (S'.comap e).toSpec w ˡ⊂ₒ S'.toSpec w :=
  letI := comapSubSpec (w := w) S' e
  ⟨fun _ => Function.bijective_id⟩

/-- The left summand of a sum interface. -/
instance inlSubSpec (S₁ : OSpec ι) (S₂ : OSpec κ) : S₁.toSpec w ⊂ₒ (S₁.sum S₂).toSpec w where
  monadLift q := ⟨⟨.inl q.input.1, q.input.2⟩, q.cont⟩
  onQuery q := ⟨.inl q.1, q.2⟩
  onResponse _ := id

/-- The right summand of a sum interface. -/
instance inrSubSpec (S₁ : OSpec ι) (S₂ : OSpec κ) : S₂.toSpec w ⊂ₒ (S₁.sum S₂).toSpec w where
  monadLift q := ⟨⟨.inr q.input.1, q.input.2⟩, q.cont⟩
  onQuery q := ⟨.inr q.1, q.2⟩
  onResponse _ := id

instance inlLawfulSubSpec (S₁ : OSpec ι) (S₂ : OSpec κ) :
    S₁.toSpec w ˡ⊂ₒ (S₁.sum S₂).toSpec w := ⟨fun _ => Function.bijective_id⟩

instance inrLawfulSubSpec (S₁ : OSpec ι) (S₂ : OSpec κ) :
    S₂.toSpec w ˡ⊂ₒ (S₁.sum S₂).toSpec w := ⟨fun _ => Function.bijective_id⟩

/-- `Impl.comap` is precomposition with the `SubSpec`'s `onQuery`. -/
theorem toQueryImpl_comap (S' : OSpec κ) (J : Impl κ ρ w) (e : ι → κ) (q : (S'.comap e).Q w) :
    (J.comap e).toQueryImpl (S'.comap e) q = J.toQueryImpl S' ⟨e q.1, q.2⟩ := rfl

/-- The untyped port map, a `SubSpec` of raw specs. -/
@[reducible] def rawSubSpec (e : ι → κ) : rawSpec ι w ⊂ₒ rawSpec κ w where
  monadLift q := ⟨(e q.input.1, q.input.2), q.cont⟩
  onQuery q := (e q.1, q.2)
  onResponse _ := id

/-- A state lens applied to a handler: run on the view, write the result back. The hidden-state
half of Caliper's `Embed` (VCVio keeps it on the handler side: `Stateful.Frame`,
`parallelStateT`). -/
noncomputable def lensImpl {τ : Type} {spec : OracleSpec τ} (get : ρ → σ) (put : ρ → σ → ρ)
    (h : QueryImpl spec (IM σ)) : QueryImpl spec (IM ρ) :=
  fun t => (fun st => ((h t) (get st) : PMF (Option (spec.Range t × σ))).map
      (Option.map fun p => (p.1, put st p.2)) : ρ → PMF (Option (spec.Range t × ρ)))

/-- **`Embed` = raw `SubSpec` + state lens.** An embedding's step law says exactly that the big
implementation, restricted along the port map, is the small one acting through the lens. -/
theorem Embed.toRaw_step {S : OSpec ι} {I : Impl ι σ w} {S' : OSpec κ} {J : Impl κ ρ w}
    (E : Embed S I S' J) (o : ι) (x : List (Word w)) :
    J.toRaw (E.e o, x) = lensImpl E.get E.put I.toRaw (o, x) := by
  funext st
  exact E.step o x st

/-! ## `Stmt.mapO` is `liftComp` -/

section mapO
variable {S' : OSpec κ} {C : CostModel} {e : ι → κ}

/-- The query lift along a port map. -/
def liftQ (S' : OSpec κ) (e : ι → κ) : QueryImpl ((S'.comap e).toSpec w) (OracleComp (S'.toSpec w)) :=
  fun q => liftM ((S'.toSpec w).query ⟨e q.1, q.2⟩)

/-- Rename the transcript of a result. -/
def renRes (e : ι → κ) (x : Res ι w) : Res κ w := (x.1.map (Query.map e), x.2)

theorem liftComp_eq_simulateQ_liftQ {α : Type} (mx : OracleComp ((S'.comap e).toSpec w) α) :
    letI := comapSubSpec (w := w) S' e
    liftComp mx (S'.toSpec w) = simulateQ (liftQ S' e) mx := rfl

theorem bind_ren {α α' : Type} (r : α → α') (mx : Den (S'.comap e) w α) (mx' : Den S' w α')
    (f : α → Den (S'.comap e) w (Res ι w)) (f' : α' → Den S' w (Res κ w))
    (h1 : mx'.run = Option.map r <$> simulateQ (liftQ S' e) mx.run)
    (h2 : ∀ a, (f' (r a)).run = Option.map (renRes e) <$> simulateQ (liftQ S' e) (f a).run) :
    (mx' >>= f').run = Option.map (renRes e) <$> simulateQ (liftQ S' e) (mx >>= f).run := by
  rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM, h1, simulateQ_bind,
    map_bind, bind_map_left]
  congr 1; funext o
  rcases o with _ | a
  · simp
  · exact h2 a

theorem ren_pure (x : Res ι w) :
    (pure (renRes e x) : Den S' w (Res κ w)).run =
      Option.map (renRes e) <$> simulateQ (liftQ S' e) (pure x : Den (S'.comap e) w (Res ι w)).run := by
  simp [simulateQ_pure]

theorem ren_tick (B cost : ℕ) (s' : State w) (d p : ℤ) :
    (tick S' B cost s' d p).run =
      Option.map (renRes e) <$> simulateQ (liftQ S' e) (tick (S'.comap e) B cost s' d p).run := by
  show pure _ = Option.map (renRes e) <$> simulateQ (liftQ S' e) (pure _)
  rw [simulateQ_pure, map_pure]
  split <;> rfl

theorem ren_stop :
    (stop S' : Den S' w (Res κ w)).run =
      Option.map (renRes e) <$> simulateQ (liftQ S' e) (stop (S'.comap e) : Den _ w (Res ι w)).run := by
  show pure none = Option.map (renRes e) <$> simulateQ (liftQ S' e) (pure none)
  rw [simulateQ_pure, map_pure]
  rfl

/-- **`Stmt.mapO` is `liftComp`.** Denoting a renamed program is lifting the denotation of the
original along the `SubSpec` (`comapSubSpec`), with the transcript renamed alongside. The clock
and the cost table are unchanged: a call costs `1` whatever its port. -/
theorem denote_mapO (S' : OSpec κ) (C : CostModel) (e : ι → κ) :
    ∀ (n B : ℕ) (c : Stmt ι w) (s : State w),
    letI := comapSubSpec (w := w) S' e
    (denote S' C n B (c.mapO e) s).run =
      Option.map (renRes e) <$> liftComp (denote (S'.comap e) C n B c s).run (S'.toSpec w) := by
  intro n
  induction n with
  | zero => intro B c s; exact ren_stop
  | succ f ih =>
    intro B c s
    rw [liftComp_eq_simulateQ_liftQ]
    cases c with
    | skip => exact ren_pure (x := ([], s, 0, 0, 0))
    | imm => exact ren_tick ..
    | mov => exact ren_tick ..
    | un => exact ren_tick ..
    | bin => exact ren_tick ..
    | memAlloc => exact ren_tick ..
    | memAllocI => exact ren_tick ..
    | memFree => exact ren_tick ..
    | memLen => exact ren_tick ..
    | memPop => exact ren_tick ..
    | memLoad d b i =>
      show (if h : _ then _ else _ : Den S' w (Res κ w)).run = Option.map (renRes e) <$>
        simulateQ (liftQ S' e) (if h : _ then _ else _ : Den _ w (Res ι w)).run
      split
      · exact ren_tick ..
      · exact ren_stop
    | memStore b i src =>
      show (if h : _ then _ else _ : Den S' w (Res κ w)).run = Option.map (renRes e) <$>
        simulateQ (liftQ S' e) (if h : _ then _ else _ : Den _ w (Res ι w)).run
      split
      · exact ren_tick ..
      · exact ren_stop
    | memPush b src =>
      show (if _ then _ else _ : Den S' w (Res κ w)).run = Option.map (renRes e) <$>
        simulateQ (liftQ S' e) (if _ then _ else _ : Den _ w (Res ι w)).run
      split
      · exact ren_tick ..
      · exact ren_stop
    | query o dsts args =>
      rw [Stmt.mapO_query, denote_query, denote_query]
      split
      · rename_i h
        rw [dite_eq_left_of_eq_true (eq_true (show args.length = (S'.comap e).dom o ∧
          dsts.length = (S'.comap e).cod o ∧ dsts.Nodup ∧ 1 ≤ B from h))]
        simp only [ask, OptionT.run_map, OptionT.run_lift]
        rw [simulateQ_map, simulateQ_bind]
        erw [simulateQ_spec_query]
        simp only [liftQ, simulateQ_pure, Functor.map_map, map_bind, map_pure]
        rfl
      · rename_i h
        rw [dite_eq_right_of_eq_false (eq_false (show ¬ (args.length = (S'.comap e).dom o ∧
          dsts.length = (S'.comap e).cod o ∧ dsts.Nodup ∧ 1 ≤ B) from h))]
        exact ren_stop
    | seq c₁ c₂ =>
      show (denote S' C f B (c₁.mapO e) s >>= _).run =
        Option.map (renRes e) <$> simulateQ (liftQ S' e) (denote (S'.comap e) C f B c₁ s >>= _).run
      refine bind_ren (renRes e) _ _ _ _ (ih B c₁ s) ?_
      rintro ⟨τ₁, s₁, t₁, d₁, p₁⟩
      refine bind_ren (renRes e) _ _ _ _ (ih _ c₂ s₁) ?_
      rintro ⟨τ₂, s₂, t₂, d₂, p₂⟩
      have := ren_pure (S' := S') (e := e) (x := (τ₁ ++ τ₂, s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂)))
      simp only [renRes, List.map_append] at this
      exact this
    | ifNZ r thn els =>
      show (if _ then _ else _ : Den S' w (Res κ w)).run = Option.map (renRes e) <$>
        simulateQ (liftQ S' e) (if _ then _ else _ : Den _ w (Res ι w)).run
      split
      · have hc : (if s.regs r = 0 then els.mapO e else thn.mapO e) =
            (if s.regs r = 0 then els else thn).mapO e := by split <;> rfl
        rw [hc]
        refine bind_ren (renRes e) _ _ _ _ (ih _ _ s) ?_
        rintro ⟨τ, s', t, d, p⟩
        exact ren_pure (x := (τ, s', C.branch + t, d, p))
      · exact ren_stop
    | whileNZ g cc b =>
      show (denote S' C f B (g.mapO e) s >>= _).run =
        Option.map (renRes e) <$> simulateQ (liftQ S' e) (denote (S'.comap e) C f B g s >>= _).run
      refine bind_ren (renRes e) _ _ _ _ (ih B g s) ?_
      rintro ⟨τg, s₁, tg, dg, pg⟩
      show (if _ then _ else _ : Den S' w (Res κ w)).run = Option.map (renRes e) <$>
        simulateQ (liftQ S' e) (if _ then _ else _ : Den _ w (Res ι w)).run
      split
      · show (if _ then _ else _ : Den S' w (Res κ w)).run = Option.map (renRes e) <$>
          simulateQ (liftQ S' e) (if _ then _ else _ : Den _ w (Res ι w)).run
        split
        · exact ren_pure (x := (τg, s₁, tg + C.branch, dg, pg))
        · refine bind_ren (renRes e) _ _ _ _ (ih _ b s₁) ?_
          rintro ⟨τb, s₂, tb, db, pb⟩
          refine bind_ren (renRes e) _ _ _ _ (ih _ (.whileNZ g cc b) s₂) ?_
          rintro ⟨τl, s₃, tl, dl, pl⟩
          have := ren_pure (S' := S') (e := e) (x := (τg ++ τb ++ τl, s₃,
            tg + C.branch + tb + tl, dg + db + dl, max pg (dg + max pb (db + pl))))
          simp only [renRes, List.map_append] at this
          exact this
      · exact ren_stop

end mapO

/-! ## `Impl.sum` is `parallelStateT` -/

/-- Two word-level handlers side by side on a sum interface, on paired states: VCVio's
`parallelStateT`, reindexed from `S₁.toSpec + S₂.toSpec` to `(S₁.sum S₂).toSpec`. -/
def sumWords {S₁ : OSpec ι} {S₂ : OSpec κ} {σ₁ σ₂ : Type} {m : Type → Type} [Functor m]
    (h₁ : QueryImpl (S₁.toSpec w) (StateT σ₁ m)) (h₂ : QueryImpl (S₂.toSpec w) (StateT σ₂ m)) :
    QueryImpl ((S₁.sum S₂).toSpec w) (StateT (σ₁ × σ₂) m)
  | ⟨.inl o, x⟩ => QueryImpl.parallelStateT h₁ h₂ (.inl ⟨o, x⟩)
  | ⟨.inr o, x⟩ => QueryImpl.parallelStateT h₁ h₂ (.inr ⟨o, x⟩)

/-- **On the Caliper side the same pairing is `Impl.sum`.** -/
theorem ofHandler_sumWords {S₁ : OSpec ι} {S₂ : OSpec κ} {σ₁ σ₂ : Type}
    (h₁ : QueryImpl (S₁.toSpec w) (StateT σ₁ (OptionT ProbComp)))
    (h₂ : QueryImpl (S₂.toSpec w) (StateT σ₂ (OptionT ProbComp))) :
    ofHandler (S₁.sum S₂) (sumWords h₁ h₂) = (ofHandler S₁ h₁).sum (ofHandler S₂ h₂) := by
  funext o x st
  obtain ⟨st₁, st₂⟩ := st
  rcases o with o | o
  · show (if hx : x.length = S₁.dom o then _ else _) =
      PMF.map _ (if hx : x.length = S₁.dom o then _ else _)
    split
    · show PMF.map _ (toPMF (OptionT.run (Prod.map id (·, st₂) <$> (h₁ _).run st₁))) =
        PMF.map _ (PMF.map _ (toPMF (OptionT.run ((h₁ _).run st₁))))
      rw [OptionT.run_map, toPMF_map, PMF.map_comp]
      erw [PMF.map_comp]
      congr 1
      funext r
      rcases r with _ | ⟨a, s₁⟩ <;> rfl
    · rw [PMF.pure_map]; rfl
  · show (if hx : x.length = S₂.dom o then _ else _) =
      PMF.map _ (if hx : x.length = S₂.dom o then _ else _)
    split
    · show PMF.map _ (toPMF (OptionT.run (Prod.map id (st₁, ·) <$> (h₂ _).run st₂))) =
        PMF.map _ (PMF.map _ (toPMF (OptionT.run ((h₂ _).run st₂))))
      rw [OptionT.run_map, toPMF_map, PMF.map_comp]
      erw [PMF.map_comp]
      congr 1
      funext r
      rcases r with _ | ⟨a, s₂⟩ <;> rfl
    · rw [PMF.pure_map]; rfl

/-- Word-level handlers of two typed oracles, side by side, through `WordIface.sum`: on a sum
query the encoded VCVio `+` handler agrees with `sumWords` of the two encoded handlers. -/
theorem WordIface.impl_sum_inl {τ₁ τ₂ : Type} {spec₁ : OracleSpec τ₁} {spec₂ : OracleSpec τ₂}
    {S₁ : OSpec ι} {S₂ : OSpec κ} (W₁ : WordIface spec₁ S₁ w) (W₂ : WordIface spec₂ S₂ w)
    {σ₁ σ₂ : Type} (h₁ : QueryImpl spec₁ (StateT σ₁ (OptionT ProbComp)))
    (h₂ : QueryImpl spec₂ (StateT σ₂ (OptionT ProbComp))) (t : τ₁) :
    sumWords (W₁.impl h₁) (W₂.impl h₂) ⟨.inl (W₁.port t), W₁.arg t⟩ =
      QueryImpl.parallelStateT h₁ h₂ (.inl t) >>= fun a => pure (W₁.ans t a) := by
  show QueryImpl.parallelStateT (W₁.impl h₁) (W₂.impl h₂) (.inl ⟨W₁.port t, W₁.arg t⟩) = _
  simp only [QueryImpl.parallelStateT]
  rw [W₁.impl_arg]
  apply StateT.ext; intro st
  simp [StateT.run_map]

end CaliperVCVio
