import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.Coercions.SubSpec
import VCVio.OracleComp.EvalDist
import VCVio.OracleComp.RunIO
import Caliper

/-!
# Interfaces and implementations: Caliper's oracle layer read as VCVio

The first layer of the bridge. Nothing here adds an oracle to Caliper: Caliper ships none but
the tape, and the user-facing oracles on the VCVio side are VCVio's own handlers
(`OracleSpec.randomOracle`, `cachingOracle`, user `QueryImpl`s).

* **A word interface is a VCVio spec.** `S.toSpec w : OracleSpec (S.Q w)`: a query is an oracle
  with exactly `S.dom o` argument words (VCVio's index = input convention), the answer a word
  vector of length `S.cod o`. One call moves `dom o + cod o` words, in the types.
* **A Caliper `Impl` is a VCVio `QueryImpl`.** Up to currying, `Impl ι σ w` *is*
  `QueryImpl (rawSpec ι w) (StateT σ (OptionT PMF))` (`implEquivRaw`, both directions `rfl`).
  Its typed view `Impl.toQueryImpl` turns an answer of the wrong length into an abort, which
  is what `Exec` makes of it (the call has no derivation).
* **A VCVio handler is a Caliper `Impl`.** `ofHandler S h` for
  `h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))`, through the measure-free fold
  `toPMF : ProbComp α → PMF α`. The two agree on every computation (`toPMF_simulateQ`).
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ ρ : Type} {w : ℕ}

/-- Word vectors of a fixed length. -/
abbrev Vec (w n : ℕ) : Type := List.Vector (Word w) n

/-! ## Interfaces -/

/-- The query type of a word interface: an oracle and exactly `S.dom o` argument words. -/
abbrev _root_.Caliper.OSpec.Q (S : OSpec ι) (w : ℕ) : Type :=
  (o : ι) × Vec w (S.dom o)

/-- **The VCVio spec of a Caliper interface.** Index = query (oracle and argument words), as
everywhere in VCVio; the answer type is the word vector of the oracle's answer arity. -/
def _root_.Caliper.OSpec.toSpec (S : OSpec ι) (w : ℕ) : OracleSpec (S.Q w) :=
  OracleSpec.ofFn fun q => Vec w (S.cod q.1)

@[simp] theorem toSpec_range (S : OSpec ι) (q : S.Q w) :
    (S.toSpec w).Range q = Vec w (S.cod q.1) := rfl

/-- The untyped mirror of Caliper's `Impl`: an oracle with its argument list in, a list out. -/
def rawSpec (ι : Type) (w : ℕ) : OracleSpec (ι × List (Word w)) :=
  OracleSpec.ofFn fun _ => List (Word w)

/-- Caliper's implementation monad, spelled the VCVio way: hidden state, abort, PMF. -/
abbrev IM (σ : Type) : Type → Type := StateT σ (OptionT PMF)

/-- The instances VCVio's query-indexed constructions (`seededFork`, `generateSeed`,
`IsPerIndexQueryBound`, caching) ask of a spec, for a Caliper interface. -/
instance instDecidableEqQ [DecidableEq ι] (S : OSpec ι) : DecidableEq (S.Q w) :=
  inferInstanceAs (DecidableEq ((o : ι) × Vec w (S.dom o)))

instance instFintypeRange (S : OSpec ι) (q : S.Q w) : Fintype ((S.toSpec w).Range q) :=
  inferInstanceAs (Fintype (Vec w (S.cod q.1)))

instance instDecidableEqRange (S : OSpec ι) (q : S.Q w) :
    DecidableEq ((S.toSpec w).Range q) :=
  inferInstanceAs (DecidableEq (Vec w (S.cod q.1)))

instance instInhabitedRange (S : OSpec ι) (q : S.Q w) : Inhabited ((S.toSpec w).Range q) :=
  ⟨List.Vector.replicate _ 0⟩

/-! ## Implementations -/

/-- **A Caliper `Impl` is a VCVio `QueryImpl`** on `rawSpec` into `StateT σ (OptionT PMF)`:
the same function, uncurried. -/
def _root_.Caliper.Impl.toRaw (I : Impl ι σ w) : QueryImpl (rawSpec ι w) (IM σ) :=
  fun q => (fun st => I q.1 q.2 st : σ → PMF (Option (List (Word w) × σ)))

/-- The inverse of `Impl.toRaw`. -/
def _root_.Caliper.Impl.ofRaw (h : QueryImpl (rawSpec ι w) (IM σ)) : Impl ι σ w :=
  fun o x st => (h (o, x) st : PMF (Option (List (Word w) × σ)))

@[simp] theorem Impl.ofRaw_toRaw (I : Impl ι σ w) : Impl.ofRaw I.toRaw = I := rfl

@[simp] theorem Impl.toRaw_ofRaw (h : QueryImpl (rawSpec ι w) (IM σ)) :
    (Impl.ofRaw h).toRaw = h := rfl

/-- The definitional equivalence: Caliper implementations are exactly VCVio handlers on the
untyped word spec into `StateT σ (OptionT PMF)`. -/
def implEquivRaw : Impl ι σ w ≃ QueryImpl (rawSpec ι w) (IM σ) where
  toFun := Impl.toRaw
  invFun := Impl.ofRaw
  left_inv _ := rfl
  right_inv _ := rfl

/-- Keep an answer only if it has the interface's length (as `Exec.query` does). -/
def shapeAns (n : ℕ) : Option (List (Word w) × σ) → Option (Vec w n × σ)
  | none => none
  | some (a, st) => if h : a.length = n then some (⟨a, h⟩, st) else none

/-- **The typed view of a Caliper implementation.** A well-shaped query goes to `I`; an
answer of the wrong length becomes an abort, which is exactly what `Exec` makes of it. -/
noncomputable def _root_.Caliper.Impl.toQueryImpl (S : OSpec ι) (I : Impl ι σ w) :
    QueryImpl (S.toSpec w) (IM σ) :=
  fun q => (fun st => (I q.1 q.2.toList st).map (shapeAns (S.cod q.1)) :
    σ → PMF (Option (Vec w (S.cod q.1) × σ)))

theorem toQueryImpl_apply (S : OSpec ι) (I : Impl ι σ w) (q : S.Q w) (st : σ) :
    (((I.toQueryImpl S q).run st).run : PMF (Option (Vec w (S.cod q.1) × σ))) =
      (I q.1 q.2.toList st).map (shapeAns (S.cod q.1)) := rfl

/-! ## The measure-free semantics of `ProbComp` -/

/-- `ProbComp`'s one primitive, the uniform `Fin (n+1)`, as a PMF. -/
noncomputable def unifPMF : QueryImpl unifSpec PMF :=
  fun n => PMF.ofFintype (fun _ : Fin (n + 1) => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

theorem unifPMF_apply (n : ℕ) (i : Fin (n + 1)) :
    (unifPMF n : PMF (Fin (n + 1))) i = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := rfl

/-- **Measure-free semantics of `ProbComp`**: fold the free monad into Mathlib's `PMF`. VCVio
forbids PMF in its own code, so this fold lives in the bridge. -/
noncomputable def toPMF {α : Type} (mx : ProbComp α) : PMF α := simulateQ unifPMF mx

@[simp] theorem toPMF_pure {α : Type} (a : α) : toPMF (pure a : ProbComp α) = PMF.pure a :=
  rfl

theorem toPMF_bind {α β : Type} (mx : ProbComp α) (my : α → ProbComp β) :
    toPMF (mx >>= my) = (toPMF mx).bind fun a => toPMF (my a) := by
  unfold toPMF
  rw [simulateQ_bind]
  rfl

theorem toPMF_map {α β : Type} (f : α → β) (mx : ProbComp α) :
    toPMF (f <$> mx) = (toPMF mx).map f := by
  rw [map_eq_bind_pure_comp, toPMF_bind]
  rfl

theorem toPMF_query (n : ℕ) : toPMF (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) =
    unifPMF n := by
  unfold toPMF
  rw [simulateQ_spec_query]

/-! ## From a VCVio handler to a Caliper implementation -/

/-- **A VCVio handler becomes a Caliper implementation.** Stateful (`σ`), randomized
(`ProbComp`), aborting (`OptionT`). A call with the wrong number of argument words cannot be
asked of the typed handler; it aborts. -/
noncomputable def ofHandler (S : OSpec ι)
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) : Impl ι σ w :=
  fun o x st =>
    if hx : x.length = S.dom o then
      (toPMF ((h ⟨o, (⟨x, hx⟩ : Vec w (S.dom o))⟩).run st).run).map
        (Option.map fun p => (List.Vector.toList p.1, p.2))
    else PMF.pure none

/-- Lift a non-aborting handler into the aborting monad. -/
def liftOpt {τ : Type} {spec : OracleSpec τ} (h : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT σ (OptionT ProbComp)) :=
  fun t => (fun st => OptionT.lift ((h t).run st) :
    σ → OptionT ProbComp (spec.Range t × σ))

/-- The same for the common non-aborting handlers (`randomOracle`, counters, signing
oracles): `StateT σ ProbComp`. -/
noncomputable def ofHandler' (S : OSpec ι)
    (h : QueryImpl (S.toSpec w) (StateT σ ProbComp)) : Impl ι σ w :=
  fun o x st =>
    if hx : x.length = S.dom o then
      (toPMF ((h ⟨o, (⟨x, hx⟩ : Vec w (S.dom o))⟩).run st)).map
        fun p => some (List.Vector.toList p.1, p.2)
    else PMF.pure none

/-- `ofHandler'` is `ofHandler` of the lifted handler. -/
theorem ofHandler'_eq (S : OSpec ι) (h : QueryImpl (S.toSpec w) (StateT σ ProbComp)) :
    ofHandler' S h = ofHandler S (liftOpt h) := by
  funext o x st
  unfold ofHandler' ofHandler
  split
  · show _ = PMF.map _ (toPMF (_ >>= fun a => pure (some a)))
    rw [toPMF_bind]
    simp only [toPMF_pure]
    rw [show (fun a => PMF.pure (some a)) = PMF.pure ∘ (some : _ → Option _) from rfl,
      PMF.bind_pure_comp, PMF.map_comp]
    rfl
  · rfl

theorem shapeAns_map_toList (n : ℕ) (r : Option (Vec w n × σ)) :
    shapeAns n (r.map fun p => (List.Vector.toList p.1, p.2)) = r := by
  rcases r with _ | ⟨⟨a, ha⟩, st⟩
  · rfl
  · simp [shapeAns, ha]

/-- **Round trip.** The typed view of `ofHandler h` is `h` with its randomness read as a
PMF: nothing is lost on well-shaped queries. -/
theorem toQueryImpl_ofHandler (S : OSpec ι)
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (q : S.Q w) (st : σ) :
    ((ofHandler S h).toQueryImpl S q st : PMF (Option (Vec w (S.cod q.1) × σ))) =
      toPMF ((h q).run st).run := by
  obtain ⟨o, ⟨x, hx⟩⟩ := q
  show PMF.map _ (ofHandler S h o x st) = _
  simp only [ofHandler, dite_eq_left hx, PMF.map_comp]
  refine (congrArg (fun f => PMF.map f _) ?_).trans (PMF.map_id _)
  funext r
  exact shapeAns_map_toList _ r

/-- **The same oracle, two readings.** Simulating any VCVio computation against `h` and
reading the result as a PMF is simulating it against the Caliper implementation made from
`h`. Naturality of `simulateQ` along the fold `toPMF`, through `StateT`/`OptionT`. -/
theorem toPMF_simulateQ (S : OSpec ι) (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp)))
    {β : Type} (mx : OracleComp (S.toSpec w) β) (σ₀ : σ) :
    toPMF (((simulateQ h mx).run σ₀).run) =
      ((simulateQ ((ofHandler S h).toQueryImpl S) mx).run σ₀).run := by
  induction mx using OracleComp.inductionOn generalizing σ₀ with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    simp only [StateT.run_bind, OptionT.run_bind, Option.elimM]
    rw [toPMF_bind]
    have hq := toQueryImpl_ofHandler S h t σ₀
    change OptionT.run (StateT.run (Impl.toQueryImpl S (ofHandler S h) t) σ₀) = _ at hq
    rw [hq]
    change PMF.bind _ _ = PMF.bind _ _
    congr 1
    funext o
    rcases o with _ | ⟨u, s₁⟩
    · rfl
    · exact ih u s₁

/-! ## Glue: losslessness and support -/

/-- **`ofHandler'` is lossless**: a non-aborting VCVio handler answers every well-formed call
with an answer of the right length, surely. -/
theorem ofHandler'_lossless (S : OSpec ι) (h : QueryImpl (S.toSpec w) (StateT σ ProbComp)) :
    (ofHandler' S h).Lossless S := by
  classical
  intro o x st hx
  simp only [ofHandler', dite_eq_left hx]
  set p := toPMF ((h ⟨o, (⟨x, hx⟩ : Vec w (S.dom o))⟩).run st)
  have hind : ∀ (a : List (Word w)) (st' : σ),
      (p.map fun q => some (List.Vector.toList q.1, q.2)) (some (a, st')) *
        ind (a.length = S.cod o) =
      (p.map fun q => (List.Vector.toList q.1, q.2)) (a, st') := by
    intro a st'
    by_cases ha : a.length = S.cod o
    · rw [ind_true ha, mul_one]
      have hmap : (p.map fun q => some (List.Vector.toList q.1, q.2)) =
          (p.map fun q => (List.Vector.toList q.1, q.2)).map some := by
        rw [PMF.map_comp]; rfl
      rw [hmap]
      have hinj : Function.Injective (some : List (Word w) × σ → _) := Option.some_injective _
      exact pmf_map_apply_of_injective _ hinj _
    · rw [ind_false ha, mul_zero, eq_comm]
      refine pmf_map_apply_of_not_mem_range _ fun q hq => ha ?_
      simp only [Prod.mk.injEq] at hq
      rw [← hq.1]; exact q.1.2
  simp_rw [hind]
  rw [← tsum_prod (f := fun a st' => (p.map fun q => (List.Vector.toList q.1, q.2)) (a, st'))]
  exact PMF.tsum_coe _

/-- A positive-probability answer of `ofHandler h` is a positive-probability answer of the
handler's `toPMF` law. -/
theorem ofHandler_apply_some (S : OSpec ι)
    (h : QueryImpl (S.toSpec w) (StateT σ (OptionT ProbComp))) (q : S.Q w) (st : σ)
    (a : Vec w (S.cod q.1)) (st' : σ) :
    ofHandler S h q.1 q.2.toList st (some (a.toList, st')) =
      toPMF ((h q).run st).run (some (a, st')) := by
  obtain ⟨o, ⟨x, hx⟩⟩ := q
  show ofHandler S h o x st _ = _
  unfold ofHandler
  rw [dite_eq_left hx]
  have hinj : Function.Injective
      (Option.map fun p : Vec w (S.cod o) × σ => (List.Vector.toList p.1, p.2)) :=
    Option.map_injective fun p q hpq => by
      simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (List.Vector.toList_injective hpq.1) hpq.2
  exact pmf_map_apply_of_injective _ hinj (some (a, st'))

end CaliperVCVio
