import CaliperVCVio.Lift

/-!
# The denotation of linked code

Caliper links Caliper code in for an oracle (`Stmt.subst`, `Stmt.link`, `Caliper/Link.lean`):
every call site `dsts ← k(args)` of a `κ` port is replaced by handler code over `ι`. On the
VCVio side, answering an oracle by other code is `simulateQ`.

* `denoteWith Q`: the denotation with the meaning of a call site given by `Q` (fuel, clock,
  call site, state), every other instruction as in `denote`. `denote_eq_denoteWith`: with the
  query arm of `denote` itself, it *is* `denote`.
* `denote_subst`: **the denotation of substituted code is the denotation of the original with
  each call site denoted by the denoted handler code**, on the same clock: handler instructions
  are charged against the budget like any code (oracles stay computationally magic: a call
  inside the handler costs `1`). `denote_link` is the sum-world case.
* `denote_subst_factor`: when the handler code is *functional* at every well-formed call site
  and positive fuel (its denotation factors through a word-level denoted handler `Hd`, a
  `QueryImpl`-shaped family that only reads the argument words and only writes the
  destinations), the denotation of the linked `WellArity` program is the original tree with each
  `ask` replaced by `Hd`: VCVio's `simulateQ` shape, with the handler's time charged to the
  clock. The pass handler and a renaming handler meet the hypothesis
  (`denote_subst_factor_pass`, `denote_subst_factor_rename`).
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ : Type} {w : ℕ}

/-- The meaning of a call site: fuel, clock, port, destinations, arguments, state. -/
abbrev CallDen (S : OSpec ι) (κ : Type) (w : ℕ) : Type :=
  ℕ → ℕ → κ → List Reg → List Reg → State w → Den S w (Res ι w)

/-- **The denotation with a given meaning of call sites.** Every other arm is `denote`'s. -/
def denoteWith (S : OSpec ι) (C : CostModel) (Q : CallDen S κ w) :
    ℕ → ℕ → Stmt κ w → State w → Den S w (Res ι w)
  | 0, _, _, _ => stop S
  | f + 1, B, c, s =>
    match c with
    | .skip => pure ([], s, 0, 0, 0)
    | .seq c₁ c₂ => do
        let (τ₁, s₁, t₁, d₁, p₁) ← denoteWith S C Q f B c₁ s
        let (τ₂, s₂, t₂, d₂, p₂) ← denoteWith S C Q f (B - t₁) c₂ s₁
        pure (τ₁ ++ τ₂, s₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂))
    | .imm d v => tick S B C.imm (s.setReg d v) 0 0
    | .query k dsts args => Q (f + 1) B k dsts args s
    | .mov d a => tick S B C.mov (s.setReg d (s.regs a)) 0 0
    | .un op d a => tick S B (C.un op) (s.setReg d (op.eval (s.regs a))) 0 0
    | .bin op d a b => tick S B (C.bin op) (s.setReg d (op.eval (s.regs a) (s.regs b))) 0 0
    | .memAlloc b n =>
        tick S B (C.memAlloc + (s.regs n).toNat * C.allocPerWord)
          (s.allocBuf b (s.regs n).toNat) (((s.regs n).toNat : ℤ) - (s.caps b : ℤ))
          (max (((s.regs n).toNat : ℤ) - (s.caps b : ℤ)) 0)
    | .memAllocI b n =>
        tick S B (C.memAlloc + n * C.allocPerWord) (s.allocBuf b n)
          ((n : ℤ) - (s.caps b : ℤ)) (max ((n : ℤ) - (s.caps b : ℤ)) 0)
    | .memFree b => tick S B C.memFree (s.allocBuf b 0) (-(s.caps b : ℤ)) 0
    | .memLen d b => tick S B C.memLen (s.setReg d (BitVec.ofNat w (s.bufs b).size)) 0 0
    | .memLoad d b i =>
        if h : (s.regs i).toNat < (s.bufs b).size then
          tick S B C.memLoad (s.setReg d (s.bufs b)[(s.regs i).toNat]) 0 0
        else stop S
    | .memStore b i src =>
        if h : (s.regs i).toNat < (s.bufs b).size then
          tick S B C.memStore (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) h)) 0 0
        else stop S
    | .memPush b src =>
        if (s.bufs b).size < s.caps b then
          tick S B C.memPush (s.setBuf b ((s.bufs b).push (s.regs src))) 0 0
        else stop S
    | .memPop b => tick S B C.memPop (s.setBuf b (s.bufs b).pop) 0 0
    | .ifNZ c thn els =>
        if C.branch ≤ B then do
          let (τ, s', t, d, p) ←
            denoteWith S C Q f (B - C.branch) (if s.regs c = 0 then els else thn) s
          pure (τ, s', C.branch + t, d, p)
        else stop S
    | .whileNZ g cc b => do
        let (τg, s₁, tg, dg, pg) ← denoteWith S C Q f B g s
        if C.branch ≤ B - tg then
          if s₁.regs cc = 0 then pure (τg, s₁, tg + C.branch, dg, pg)
          else do
            let (τb, s₂, tb, db, pb) ← denoteWith S C Q f (B - tg - C.branch) b s₁
            let (τl, s₃, tl, dl, pl) ←
              denoteWith S C Q f (B - tg - C.branch - tb) (.whileNZ g cc b) s₂
            pure (τg ++ τb ++ τl, s₃, tg + C.branch + tb + tl, dg + db + dl,
              max pg (dg + max pb (db + pl)))
        else stop S

variable {S : OSpec ι} {C : CostModel}

/-- **Substitution commutes with denotation.** The denotation of `c.subst h` is the denotation
of `c` with each call site denoted by the denoted handler code at that site, at the same fuel
and on the same clock. -/
theorem denote_subst (h : Handler ι κ w) :
    ∀ (n B : ℕ) (c : Stmt κ w) (s : State w),
      denote S C n B (c.subst h) s =
        denoteWith S C (fun n B k dsts args s => denote S C n B (h k dsts args) s) n B c s := by
  intro n
  induction n with
  | zero => intro B c s; rfl
  | succ f ih =>
    intro B c s
    cases c with
    | seq c₁ c₂ =>
      show denote S C f B (c₁.subst h) s >>= _ = denoteWith S C _ f B c₁ s >>= _
      rw [ih]
      congr 1; funext x
      obtain ⟨τ₁, s₁, t₁, d₁, p₁⟩ := x
      show denote S C f _ (c₂.subst h) s₁ >>= _ = denoteWith S C _ f _ c₂ s₁ >>= _
      rw [ih]
    | ifNZ r thn els =>
      show (if C.branch ≤ B then
            denote S C f _ (if s.regs r = 0 then els.subst h else thn.subst h) s >>= _
          else stop S) = (if C.branch ≤ B then denoteWith S C _ f _ _ s >>= _ else stop S)
      have : (if s.regs r = 0 then els else thn).subst h =
          (if s.regs r = 0 then els.subst h else thn.subst h) := by split <;> rfl
      rw [← this, ih]
    | whileNZ g cc b =>
      show denote S C f B (g.subst h) s >>= _ = denoteWith S C _ f B g s >>= _
      rw [ih]
      congr 1; funext x
      obtain ⟨τg, s₁, tg, dg, pg⟩ := x
      show (if _ then (if _ then _ else (denote S C f _ (b.subst h) s₁ >>= _)) else stop S) =
        (if _ then (if _ then _ else (denoteWith S C _ f _ b s₁ >>= _)) else stop S)
      rw [ih]
      congr 3; funext y
      obtain ⟨τb, s₂, tb, db, pb⟩ := y
      show denote S C f _ ((Stmt.whileNZ g cc b).subst h) s₂ >>= _ =
        denoteWith S C _ f _ (.whileNZ g cc b) s₂ >>= _
      rw [ih]
    | _ => rfl

/-- The query arm of `denote`, as a call-site meaning. -/
def denoteQuery (S : OSpec ι) (C : CostModel) : CallDen S ι w :=
  fun n B o dsts args s => denote S C n B (.query o dsts args) s

/-- **With `denote`'s own query arm, `denoteWith` is `denote`.** -/
theorem denote_eq_denoteWith (n B : ℕ) (c : Stmt ι w) (s : State w) :
    denote S C n B c s = denoteWith S C (denoteQuery S C) n B c s := by
  have := denote_subst (S := S) (C := C) (Handler.pass) n B c s
  rw [Stmt.subst_pass] at this
  exact this

/-- **The denotation of linked code** (the sum-world case `Stmt.link`): left calls stay calls,
right calls are denoted by the handler code. -/
theorem denote_link (h : Handler ι κ w) (n B : ℕ) (c : Stmt (ι ⊕ κ) w) (s : State w) :
    denote S C n B (c.link h) s =
      denoteWith S C (fun n B k dsts args s => match k with
        | .inl o => denote S C n B (.query o dsts args) s
        | .inr k => denote S C n B (h k dsts args) s) n B c s := by
  unfold Stmt.link
  rw [denote_subst]
  congr 1
  funext n B k dsts args s
  rcases k with o | k <;> rfl

/-! ## Functional handlers: the `simulateQ` shape -/

/-- A **denoted word-level handler**: at fuel `n` and clock `B`, answer a `κ`-call by an
`ι`-computation, returning the inner transcript, the answer words and the time spent. -/
abbrev WordHandlerDen (S : OSpec ι) (SJ : OSpec κ) (w : ℕ) : Type :=
  ℕ → ℕ → (q : SJ.Q w) → Den S w (Transcript ι w × Vec w (SJ.cod q.1) × ℕ)

/-- The call-site meaning of a denoted word-level handler: the arity checks of `Exec.query`,
then the handler in place of `ask`, its answer written to the destinations, its time charged.
-/
def callOfHandler (S : OSpec ι) (SJ : OSpec κ) (Hd : WordHandlerDen S SJ w) : CallDen S κ w :=
  fun n B k dsts args s =>
    if h : args.length = SJ.dom k ∧ dsts.length = SJ.cod k ∧ dsts.Nodup then
      (fun r : Transcript ι w × Vec w (SJ.cod k) × ℕ =>
          ((r.1, s.setRegs dsts r.2.1.toList, r.2.2, 0, 0) : Res ι w)) <$>
        Hd n B ⟨k, ⟨args.map s.regs, by rw [List.length_map]; exact h.1⟩⟩
    else stop S

/-- **Call-site meanings only matter at positive fuel and at well-formed call sites.**
`denoteWith` consults `Q` only at fuel `f + 1` and only at the call sites of the program, so two
meanings that agree there give the same denotation of every program whose call sites are
well-formed for `SJ` (`Stmt.WellArity`). -/
theorem denoteWith_congr (SJ : OSpec κ) {Q Q' : CallDen S κ w}
    (hQ : ∀ n B k dsts args s, args.length = SJ.dom k ∧ dsts.length = SJ.cod k ∧ dsts.Nodup →
      Q (n + 1) B k dsts args s = Q' (n + 1) B k dsts args s) :
    ∀ (n : ℕ) (c : Stmt κ w), c.WellArity SJ → ∀ (B : ℕ) (s : State w),
      denoteWith S C Q n B c s = denoteWith S C Q' n B c s := by
  intro n
  induction n with
  | zero => intro c _ B s; rfl
  | succ f ih =>
    intro c hc B s
    cases c with
    | query k dsts args => exact hQ f B k dsts args s hc
    | seq c₁ c₂ =>
      simp only [denoteWith, ih c₁ hc.1, ih c₂ hc.2]
    | ifNZ r thn els =>
      have hsel : (if s.regs r = 0 then els else thn).WellArity SJ := by
        split
        · exact hc.2
        · exact hc.1
      simp only [denoteWith, ih _ hsel]
    | whileNZ g cc b =>
      have hw : (Stmt.whileNZ g cc b).WellArity SJ := hc
      simp only [denoteWith, ih g hc.1, ih b hc.2, ih _ hw]
    | _ => rfl

/-- **Linking a functional handler is substituting its denotation for `ask`.** If at every
well-formed call site the denoted handler code factors through `Hd` (it reads only the argument
words, writes only the destinations, is memory-neutral), the linked program's denotation is the
original program's tree with each call answered by `Hd` and charged its time: VCVio's
`simulateQ` shape on the call-site level. The factorization is needed only at positive fuel (the
only fuel at which `denoteWith` consults a call site) and only at well-formed call sites (the
program is `WellArity`); `denote_subst_factor_pass` and `denote_subst_factor_rename` exhibit
handlers that meet it. -/
theorem denote_subst_factor (SJ : OSpec κ) (h : Handler ι κ w) (Hd : WordHandlerDen S SJ w)
    (hfac : ∀ n B k dsts args s,
      args.length = SJ.dom k ∧ dsts.length = SJ.cod k ∧ dsts.Nodup →
      denote S C (n + 1) B (h k dsts args) s = callOfHandler S SJ Hd (n + 1) B k dsts args s)
    (n B : ℕ) (c : Stmt κ w) (hc : c.WellArity SJ) (s : State w) :
    denote S C n B (c.subst h) s = denoteWith S C (callOfHandler S SJ Hd) n B c s := by
  rw [denote_subst]
  exact denoteWith_congr SJ (fun n B k dsts args s hk => hfac n B k dsts args s hk) n c hc B s

/-- The pass handler is functional: its denoted word-level handler is one `ask`, charged `1`,
when the clock allows it. -/
noncomputable def passHandlerDen (S : OSpec ι) : WordHandlerDen S S w :=
  fun _ B q => if 1 ≤ B then
      (fun a : Vec w (S.cod q.1) => (([⟨q.1, q.2.toList, a.toList⟩] : Transcript ι w), a, 1)) <$>
        ask S q
    else stop S

theorem denoteQuery_eq_callOfHandler (n B : ℕ) (o : ι) (dsts args : List Reg) (s : State w) :
    denoteQuery S C (n + 1) B o dsts args s = callOfHandler S S (passHandlerDen S) (n + 1) B o dsts args s := by
  unfold denoteQuery callOfHandler passHandlerDen
  rw [denote_query]
  by_cases h3 : args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup
  · rw [dite_eq_left_of_eq_true (eq_true h3)]
    by_cases hB : 1 ≤ B
    · rw [dite_eq_left_of_eq_true (eq_true ⟨h3.1, h3.2.1, h3.2.2, hB⟩), ite_eq_left hB, Functor.map_map]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false fun h => hB h.2.2.2), ite_eq_right hB]
      rfl
  · rw [dite_eq_right_of_eq_false (eq_false fun h => h3 ⟨h.1, h.2.1, h.2.2.1⟩),
      dite_eq_right_of_eq_false (eq_false h3)]

/-- **Non-vacuity, the pass handler.** The pass handler meets `denote_subst_factor`'s
hypothesis with `passHandlerDen`, so every well-formed program's denotation is the
`callOfHandler` form of itself. -/
theorem denote_subst_factor_pass (n B : ℕ) (c : Stmt ι w) (hc : c.WellArity S) (s : State w) :
    denote S C n B c s = denoteWith S C (callOfHandler S S (passHandlerDen S)) n B c s := by
  have := denote_subst_factor (S := S) (C := C) S Handler.pass (passHandlerDen S)
    (fun n B o dsts args s _ => denoteQuery_eq_callOfHandler n B o dsts args s) n B c hc s
  rwa [Stmt.subst_pass] at this

/-- The renaming handler: a `κ`-call becomes the same call at port `e k`. -/
def renameHandler (e : κ → ι) : Handler ι κ w := fun k dsts args => .query (e k) dsts args

/-- Its denoted word-level handler: one `ask` at the renamed port, charged `1`. -/
noncomputable def renameHandlerDen (S : OSpec ι) (e : κ → ι) : WordHandlerDen S (S.comap e) w :=
  fun _ B q => if 1 ≤ B then
      (fun a : Vec w (S.cod (e q.1)) =>
        (([⟨e q.1, q.2.toList, a.toList⟩] : Transcript ι w), a, 1)) <$> ask S ⟨e q.1, q.2⟩
    else stop S

/-- **Non-vacuity, a proper handler.** Renaming ports by handler code meets the factorization
hypothesis (at every call site and positive fuel), so `denote_subst_factor` applies to it. -/
theorem renameHandler_factor (e : κ → ι) (n B : ℕ) (k : κ) (dsts args : List Reg)
    (s : State w) :
    denote S C (n + 1) B (renameHandler e k dsts args) s =
      callOfHandler S (S.comap e) (renameHandlerDen S e) (n + 1) B k dsts args s := by
  unfold renameHandler callOfHandler renameHandlerDen
  rw [denote_query]
  by_cases h3 : args.length = S.dom (e k) ∧ dsts.length = S.cod (e k) ∧ dsts.Nodup
  · rw [dite_eq_left_of_eq_true (eq_true (show args.length = (S.comap e).dom k ∧
      dsts.length = (S.comap e).cod k ∧ dsts.Nodup from h3))]
    by_cases hB : 1 ≤ B
    · rw [dite_eq_left_of_eq_true (eq_true ⟨h3.1, h3.2.1, h3.2.2, hB⟩), ite_eq_left hB,
        Functor.map_map]
      rfl
    · rw [dite_eq_right_of_eq_false (eq_false fun h => hB h.2.2.2), ite_eq_right hB]
      rfl
  · rw [dite_eq_right_of_eq_false (eq_false fun h => h3 ⟨h.1, h.2.1, h.2.2.1⟩),
      dite_eq_right_of_eq_false (eq_false (show ¬ (args.length = (S.comap e).dom k ∧
        dsts.length = (S.comap e).cod k ∧ dsts.Nodup) from h3))]

/-- `denote_subst_factor` instantiated at the renaming handler. -/
theorem denote_subst_factor_rename (e : κ → ι) (n B : ℕ) (c : Stmt κ w)
    (hc : c.WellArity (S.comap e)) (s : State w) :
    denote S C n B (c.subst (renameHandler e)) s =
      denoteWith S C (callOfHandler S (S.comap e) (renameHandlerDen S e)) n B c s :=
  denote_subst_factor (S.comap e) (renameHandler e) (renameHandlerDen S e)
    (fun n B k dsts args s _ => renameHandler_factor e n B k dsts args s) n B c hc s

end CaliperVCVio
