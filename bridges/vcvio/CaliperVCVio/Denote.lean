import CaliperVCVio.Spec

/-!
# The denotation of a Caliper program as a VCVio computation

A Caliper program is a deterministic oracle strategy (`Exec.coherent`): given the answers so
far it stops, faults, or asks the next question. `denote` builds that strategy as VCVio's free
monad over `S.toSpec w`, with two cut-offs that make it a finite tree:

* `fuel` bounds the recursion depth, exactly as in the reference interpreter `run`;
* the **clock** `B` is a time budget: every instruction is charged its price *before* it
  runs, and a step whose price exceeds the remaining budget fails. A call is priced exactly
  `1` (owner decision D1), whatever the cost table; there is no per-port price.

Failure (`OptionT`'s `none`) collects faults (ill-shaped call, out-of-range access, `memPush`
without capacity), clock-out and fuel-out. Successes carry the transcript and the outcome, so
both `wp` and `wpT` observables are visible.

`denote` is kept separate from Caliper's `run` (it is not a refactoring of `run` into a
monadic interpreter); the two are related by `CaliperVCVio.walk_denote_iff`
(`Adequacy.lean`).
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ : Type} {w : ℕ}

/-- A successful run: the transcript and the outcome (state, time, net, peak). -/
abbrev Res (ι : Type) (w : ℕ) : Type := Transcript ι w × Outcome w

/-- The denotation monad: queries to `S`, plus failure. -/
abbrev Den (S : OSpec ι) (w : ℕ) : Type → Type := OptionT (OracleComp (S.toSpec w))

/-- One query, as a `Den` action. -/
def ask (S : OSpec ι) (q : S.Q w) : Den S w (Vec w (S.cod q.1)) :=
  OptionT.lift (liftM ((S.toSpec w).query q))

/-- Charge `cost` against the budget `B` and return a query-free step. -/
def tick (S : OSpec ι) (B cost : ℕ) (s' : State w) (d p : ℤ) : Den S w (Res ι w) :=
  OptionT.mk (pure (if cost ≤ B then some ([], s', cost, d, p) else none))

/-- A program fault, clock-out or fuel-out. -/
def stop (S : OSpec ι) {α : Type} : Den S w α := OptionT.mk (pure none)

/-- **The query arm**: the arity checks and the clock, then one `ask`; a call costs `1`. -/
def queryArm (S : OSpec ι) (B : ℕ) (o : ι) (dsts args : List Reg) (s : State w) :
    Den S w (Res ι w) :=
  if h : args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧ 1 ≤ B
  then do
    let a ← ask S ⟨o, ⟨args.map s.regs, by rw [List.length_map]; exact h.1⟩⟩
    pure ([⟨o, args.map s.regs, a.toList⟩], s.setRegs dsts a.toList, 1, 0, 0)
  else stop S

/-- The meaning of a call site: fuel, clock, port, destinations, arguments, state. -/
abbrev CallDen (S : OSpec ι) (κ : Type) (w : ℕ) : Type :=
  ℕ → ℕ → κ → List Reg → List Reg → State w → Den S w (Res ι w)

/-- **The denotation with a given meaning of call sites** `Q`; every other arm is the matching
`Exec` rule read as a `Den` action, plus the clock check. -/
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

/-- **The denotation.** `denoteWith` with the query arm: every arm is the matching `Exec` rule
(and `run` arm) read as a `Den` action, plus the clock check. Linking (`Link.lean`) reuses the
same recursion with call sites denoted by handler code, so the cost rules live in one place. -/
abbrev denote (S : OSpec ι) (C : CostModel) : ℕ → ℕ → Stmt ι w → State w → Den S w (Res ι w) :=
  denoteWith S C (fun _ B o dsts args s => queryArm S B o dsts args s)

section denote_lemmas
variable {S : OSpec ι} {C : CostModel}

@[simp] theorem denote_zero (B : ℕ) (c : Stmt ι w) (s : State w) :
    denote S C 0 B c s = stop S := rfl

/-- The query arm, spelled out: arity checks and the clock, then one `ask`. -/
theorem denote_query (f B : ℕ) (o : ι) (dsts args : List Reg) (s : State w) :
    denote S C (f + 1) B (.query o dsts args) s =
      if h : args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧ 1 ≤ B
      then (fun a : Vec w (S.cod o) =>
          (([⟨o, args.map s.regs, a.toList⟩], s.setRegs dsts a.toList, 1, 0, 0) :
            Res ι w)) <$>
        ask S ⟨o, ⟨args.map s.regs, by rw [List.length_map]; exact h.1⟩⟩
      else stop S := by
  simp only [denote, denoteWith, queryArm, map_eq_pure_bind]

end denote_lemmas

/-! ## Running a denotation -/

/-- Run a `Den` computation against a Caliper implementation, as a PMF. Three kinds of
missing mass, three places:
* oracle abort (`I` returns `none`, or an answer of the wrong length): the outer `none`;
* program fault, clock-out, fuel-out: `some (none, σ')`;
* success within the clock: `some (some x, σ')`. -/
noncomputable def runPMF (S : OSpec ι) (I : Impl ι σ w) {α : Type} (mx : Den S w α) (σ₀ : σ) :
    PMF (Option (Option α × σ)) :=
  ((simulateQ (I.toQueryImpl S) mx.run).run σ₀).run

/-- The observable on a run's result: successes only. -/
def obs (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) : Option (Option (Res ι w) × σ) → ℝ≥0∞
  | some (some (τ, r), σ') => f τ r σ'
  | _ => 0

/-- The law of the fuel-`n`, clock-`B` denotation, integrated against `f`. -/
noncomputable def denoteLaw (S : OSpec ι) (C : CostModel) (I : Impl ι σ w) (n B : ℕ)
    (c : Stmt ι w) (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑' x, runPMF S I (denote S C n B c s) σ₀ x * obs f x

/-- Run a `Den` computation against a VCVio handler: an ordinary `ProbComp`. -/
def runVCV (S : OSpec ι) (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp)))
    {α : Type} (mx : Den S w α) (σ₀ : σ) : ProbComp (Option (Option α × σ)) :=
  ((simulateQ h mx.run).run σ₀).run

theorem toPMF_runVCV (S : OSpec ι) (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp)))
    {α : Type} (mx : Den S w α) (σ₀ : σ) :
    toPMF (runVCV S h mx σ₀) = runPMF S (ofHandler S h) mx σ₀ :=
  toPMF_simulateQ S h mx.run σ₀

end CaliperVCVio
