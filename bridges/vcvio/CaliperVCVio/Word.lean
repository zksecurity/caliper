import CaliperVCVio.Bounds

/-!
# The word interface of a typed oracle

A user's oracle is a typed VCVio spec `spec : OracleSpec τ` with a handler (VCVio's own
`randomOracle`, `cachingOracle`, a signing oracle, or a user `QueryImpl`). Caliper sees
fixed-arity words. The bridge object between the two is a **word interface**
`WordIface spec S w`: queries are encoded injectively and parsed back (a malformed word query,
e.g. a non-canonical point encoding, parses to `none` and aborts), answers are encoded
injectively. The encoding is the one proof obligation the user discharges per oracle; with
`Codec`s it is `dec_enc`.

* `W.impl h`: the typed handler at word level; `W.toImpl h`: the Caliper `Impl` (one oracle
  definition, the user's VCVio handler).
* `W.toTyped`, `W.decode`: a Caliper program's word-level denotation read as a typed VCVio
  computation. `decode` preserves total query bounds (`decode_isTotalQueryBound`).
* `simulateQ_impl`: **the commuting square.** Simulating a word-level computation against the
  encoded oracle is simulating its typed decoding against the typed oracle.
* `WordIface.sum`: word interfaces of two oracles side by side, on the sum interface.
-/

open OracleSpec OracleComp
open scoped ENNReal

namespace CaliperVCVio

open Caliper

variable {ι κ σ : Type} {w : ℕ}

/-- The word interface of a typed oracle. -/
structure WordIface {τ : Type} (spec : OracleSpec τ) (S : OSpec ι) (w : ℕ) where
  /-- The port a typed query goes to. -/
  port : τ → ι
  /-- Encode a typed query as the port's argument words. -/
  arg : (t : τ) → Vec w (S.dom (port t))
  /-- Parse a word query; `none` = malformed, the call aborts. -/
  parse : S.Q w → Option τ
  parse_arg : ∀ t, parse ⟨port t, arg t⟩ = some t
  port_parse : ∀ q t, parse q = some t → port t = q.1
  /-- Encode a typed answer as the port's answer words. -/
  ans : (t : τ) → spec.Range t → Vec w (S.cod (port t))
  ans_injective : ∀ t, Function.Injective (ans t)

namespace WordIface

variable {τ : Type} {spec : OracleSpec τ} {S : OSpec ι}

/-- The encoded answer, at the port the word query named. -/
def ansAt (W : WordIface spec S w) (q : S.Q w) (t : τ) (h : W.parse q = some t)
    (a : spec.Range t) : Vec w (S.cod q.1) :=
  (W.ans t a).congr (congrArg S.cod (W.port_parse q t h))

/-- **The oracle at word level**: parse, call the typed handler, encode the answer. -/
def impl {m : Type → Type} [Monad m] (W : WordIface spec S w)
    (h : QueryImpl spec (StateT σ (OptionT m))) :
    QueryImpl (S.toSpec w) (StateT σ (OptionT m)) :=
  fun q => match hq : W.parse q with
    | none => failure
    | some t => W.ansAt q t hq <$> h t

/-- The Caliper implementation of a typed oracle: one definition, the user's VCVio handler. -/
noncomputable def toImpl (W : WordIface spec S w)
    (h : QueryImpl spec (StateT σ (OptionT ProbComp))) : Impl ι σ w :=
  ofHandler S (W.impl h)

/-- **A Caliper program as a typed VCVio computation**: each word query is parsed and asked of
the typed oracle; the answer is encoded back. -/
def toTyped (W : WordIface spec S w) : QueryImpl (S.toSpec w) (OptionT (OracleComp spec)) :=
  fun q => match hq : W.parse q with
    | none => failure
    | some t => W.ansAt q t hq <$> OptionT.lift (liftM (spec.query t))

/-- Decode a word-level computation into a typed one (failures merged). -/
def decode (W : WordIface spec S w) {α : Type} (mx : Den S w α) : OptionT (OracleComp spec) α :=
  OptionT.mk (Option.join <$> (simulateQ W.toTyped mx.run).run)

/-- The encoded handler answers an encoded query with the encoded typed answer. -/
theorem impl_arg {m : Type → Type} [Monad m] (W : WordIface spec S w)
    (h : QueryImpl spec (StateT σ (OptionT m))) (t : τ) :
    W.impl h ⟨W.port t, W.arg t⟩ = W.ans t <$> h t := by
  unfold impl
  split
  · rename_i hq; rw [W.parse_arg] at hq; cases hq
  · rename_i t' hq
    have : t' = t := by rw [W.parse_arg] at hq; exact (Option.some.inj hq).symm
    subst this
    rfl

theorem failure_bind_stateT {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → StateT σ (OptionT m) β) : (failure : StateT σ (OptionT m) α) >>= f = failure := by
  apply StateT.ext; intro st
  rw [StateT.run_bind]
  apply OptionT.ext
  simp only [StateT.run, OptionT.run_bind]
  change Option.elimM (OptionT.run (failure : OptionT m (α × σ))) _ _ =
    OptionT.run (failure : OptionT m (β × σ))
  rw [OptionT.run_failure, OptionT.run_failure]
  simp [Option.elimM]

theorem run_map_lift {τ' : Type} {spec' : OracleSpec τ'} {α β : Type} (f : α → β)
    (x : OracleComp spec' α) :
    (f <$> (OptionT.lift x : OptionT (OracleComp spec') α)).run = (fun a => some (f a)) <$> x := by
  simp [OptionT.run_map, OptionT.run_lift]

/-- **The commuting square.** Simulating a word-level computation against the encoded oracle is
simulating its typed decoding against the typed oracle (failures merged). This is what lets a
VCVio security proof about the typed oracle speak about the Caliper program. -/
theorem simulateQ_impl {m : Type → Type} [Monad m] [LawfulMonad m] (W : WordIface spec S w)
    (h : QueryImpl spec (StateT σ (OptionT m))) {α : Type} (mx : OracleComp (S.toSpec w) α) :
    simulateQ (W.impl h) mx =
      (simulateQ h (simulateQ W.toTyped mx).run >>= fun o => o.elim failure pure) := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure]
    show pure a = (pure (some a) : StateT σ (OptionT m) (Option α)) >>= _
    rw [pure_bind]
    rfl
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    rw [OptionT.run_bind, Option.elimM]
    unfold impl toTyped
    split
    · rename_i hq
      rw [failure_bind_stateT]
      show _ = simulateQ h ((pure none : OracleComp spec (Option _)) >>= _) >>= _
      rw [pure_bind]
      show _ = (pure none : StateT σ (OptionT m) _) >>= _
      rw [pure_bind]
      rfl
    · rename_i t hq
      erw [run_map_lift]
      rw [bind_map_left, simulateQ_bind, simulateQ_spec_query, bind_assoc]
      erw [bind_map_left]
      rfl

/-- **Decoding preserves total query bounds**: a word query becomes at most one typed query. -/
theorem toTyped_isTotalQueryBound (W : WordIface spec S w) {α : Type}
    {t : OracleComp (S.toSpec w) α} {n : ℕ} (ht : IsTotalQueryBound t n) :
    IsTotalQueryBound (simulateQ W.toTyped t).run n := by
  induction t using OracleComp.inductionOn generalizing n with
  | pure a => trivial
  | query_bind q k ih =>
    rw [isTotalQueryBound_query_bind_iff] at ht
    rw [simulateQ_bind, simulateQ_spec_query, OptionT.run_bind, Option.elimM]
    unfold toTyped
    split
    · show IsTotalQueryBound ((pure none : OracleComp spec _) >>= _) n
      rw [pure_bind]; trivial
    · rename_i t' hq
      erw [run_map_lift]
      rw [bind_map_left]
      refine isTotalQueryBound_query_bind_iff.mpr ⟨ht.1, fun u => ?_⟩
      simp only [Option.elim]
      exact ih _ (ht.2 _)

theorem decode_isTotalQueryBound (W : WordIface spec S w) {α : Type} {mx : Den S w α} {n : ℕ}
    (h : IsTotalQueryBound mx.run n) : IsTotalQueryBound (W.decode mx).run n := by
  unfold decode
  rw [OptionT.run_mk]
  exact (isQueryBound_map_iff _ _ _ _ _).mpr (W.toTyped_isTotalQueryBound h)

/-- **A Caliper program's typed denotation makes at most `B` typed queries** on every path. -/
theorem decode_denote_isTotalQueryBound (W : WordIface spec S w) (C : CostModel) (n B : ℕ)
    (c : Stmt ι w) (s : State w) :
    IsTotalQueryBound (W.decode (denote S C n B c s)).run B :=
  W.decode_isTotalQueryBound (denote_isTotalQueryBound n B c s)

end WordIface

/-! ## Codecs -/

/-- A word codec: an injective encoding into `n` words with a parser. -/
structure Codec (α : Type) (w n : ℕ) where
  enc : α → Vec w n
  dec : Vec w n → Option α
  dec_enc : ∀ a, dec (enc a) = some a

theorem Codec.enc_injective {α : Type} {n : ℕ} (K : Codec α w n) : Function.Injective K.enc :=
  fun a b h => Option.some.inj ((K.dec_enc a).symm.trans (h ▸ K.dec_enc b))

/-- The one-port interface with `n` argument and `m` answer words. -/
def onePort (n m : ℕ) : OSpec Unit := ⟨fun _ => n, fun _ => m⟩

/-- The word interface of a single typed oracle `A →ₒ B`, from two codecs. -/
def WordIface.single {A B : Type} {n m : ℕ} (KA : Codec A w n) (KB : Codec B w m) :
    WordIface (A →ₒ B) (onePort n m) w where
  port _ := ()
  arg := KA.enc
  parse q := KA.dec q.2
  parse_arg := KA.dec_enc
  port_parse _ _ _ := rfl
  ans _ := KB.enc
  ans_injective _ := KB.enc_injective

/-- **Word interfaces side by side**: two typed oracles on the sum interface. VCVio's
`spec₁ + spec₂` is indexed by `τ₁ ⊕ τ₂`, Caliper's `S₁.sum S₂` by `ι ⊕ κ`. -/
def WordIface.sum {τ₁ τ₂ : Type} {spec₁ : OracleSpec τ₁} {spec₂ : OracleSpec τ₂}
    {S₁ : OSpec ι} {S₂ : OSpec κ} (W₁ : WordIface spec₁ S₁ w) (W₂ : WordIface spec₂ S₂ w) :
    WordIface (spec₁ + spec₂) (S₁.sum S₂) w where
  port := Sum.elim (Sum.inl ∘ W₁.port) (Sum.inr ∘ W₂.port)
  arg
    | .inl t => W₁.arg t
    | .inr t => W₂.arg t
  parse
    | ⟨.inl o, x⟩ => (W₁.parse ⟨o, x⟩).map Sum.inl
    | ⟨.inr o, x⟩ => (W₂.parse ⟨o, x⟩).map Sum.inr
  parse_arg
    | .inl t => by simp [W₁.parse_arg]
    | .inr t => by simp [W₂.parse_arg]
  port_parse
    | ⟨.inl o, x⟩, t, h => by
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t₁, h₁, rfl⟩ := h
      simpa using W₁.port_parse _ _ h₁
    | ⟨.inr o, x⟩, t, h => by
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t₂, h₂, rfl⟩ := h
      simpa using W₂.port_parse _ _ h₂
  ans
    | .inl t => W₁.ans t
    | .inr t => W₂.ans t
  ans_injective
    | .inl t => W₁.ans_injective t
    | .inr t => W₂.ans_injective t

end CaliperVCVio

namespace CaliperVCVio.WordIface
open Caliper OracleSpec OracleComp
variable {ι σ : Type} {w : ℕ} {τ : Type} {spec : OracleSpec τ} {S : OSpec ι}

/-- The word-level handler of a non-aborting typed handler, for a word interface whose parser
is total. -/
def implT (W : WordIface spec S w) (parseT : S.Q w → τ) (hp : ∀ q, W.parse q = some (parseT q))
    (h : QueryImpl spec (StateT σ ProbComp)) : QueryImpl (S.toSpec w) (StateT σ ProbComp) :=
  fun q => W.ansAt q (parseT q) (hp q) <$> h (parseT q)

theorem impl_liftOpt (W : WordIface spec S w) (parseT : S.Q w → τ)
    (hp : ∀ q, W.parse q = some (parseT q)) (h : QueryImpl spec (StateT σ ProbComp)) :
    W.impl (liftOpt h) = liftOpt (W.implT parseT hp h) := by
  funext q
  unfold impl
  split
  · rename_i hq; rw [hp] at hq; cases hq
  · rename_i t hq
    obtain rfl : t = parseT q := Option.some.inj (hq.symm.trans (hp q))
    apply StateT.ext; intro st
    apply OptionT.ext
    erw [StateT.run_map, OptionT.run_map]
    change (Option.map _) <$> (OptionT.lift ((h (parseT q)).run st)).run =
      (OptionT.lift ((W.implT parseT hp h q).run st)).run
    simp [OptionT.run_lift, implT, StateT.run_map]

/-- **A total word interface over a non-aborting handler gives a lossless implementation.** -/
theorem toImpl_liftOpt_lossless (W : WordIface spec S w) (parseT : S.Q w → τ)
    (hp : ∀ q, W.parse q = some (parseT q)) (h : QueryImpl spec (StateT σ ProbComp)) :
    (W.toImpl (liftOpt h)).Lossless S := by
  unfold toImpl
  rw [impl_liftOpt W parseT hp h, ← ofHandler'_eq]
  exact ofHandler'_lossless _ _

end CaliperVCVio.WordIface
