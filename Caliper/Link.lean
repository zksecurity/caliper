import Caliper.Loop
import Caliper.Count

/-!
# Linking: Caliper code as an oracle implementation

Owner decision D3: adversaries are Caliper code with oracle calls, and extractors,
simulators and reductions are Caliper programs that run adversary code, answer its calls
with their own code and rewind it by running it again. This module is the linking layer
of the design of record `docs/design/linking.md` (§1–§5).

* **Syntax.** A handler `h : Handler ι κ w` is a macro: code over `ι` for each call site
  (port, destination registers, argument registers) of a `κ` port. `Stmt.subst h` replaces
  every call by its expansion; `Stmt.link h` on `Stmt (ι ⊕ κ) w` is the case that keeps the
  `ι` ports. Laws: `subst_pass`, `subst_mapO`, `subst_subst`, `link_mapO_inl`/`inr`,
  `subst_unroll`.
* **Separation.** A `Footprint` names the handler-private registers and buffers. The linked
  code must satisfy `Stmt.Avoids F` (decidable; reads, writes and dead code alike), and
  every handler obligation is quantified over well-shaped call sites (`CallSite`) only.
* **The sure half.** `HandlerSafe`: outside the footprint each expansion writes only its
  destinations and touches only private buffers, keeps the handler invariant, takes at most
  `K` time, is memory-neutral and peaks at most `Mh`. `Exec.subst_sim` projects every run
  of `c.subst h` to a run of `c` (any abstract start agreeing off the footprint); its
  tracking form `Exec.subst_sim_track` also carries a ghost of the handler state along the
  abstract transcript (`HandlerTracks`, `Steps`). Worst-case resources `Stmt.Bound` transfer
  by `Stmt.Bound.subst`: time `K · T`, net `D`, peak `M + Mh`.
* **What "implements" means.** `Implements` adds an abstraction `α` of the private state
  (and of the outer implementation's hidden state) and the exact per-call equation `dist`:
  the law of the answer the expansion leaves in the destinations, with the abstraction
  afterwards, is one step of the abstract oracle (`Impl.callExp`; a call itself is one such
  step, `wpT_query_callExp`). `Implements.pass`: calls implement themselves;
  `Implements.sum_pass`: over a stateless outer world, a handler for `κ` extends to the
  sum handler that passes the outer calls through, as `ProbTriple.link` needs.
* **The hard lemma.** `Implements.coupled`: the linked code against `I` and the original
  code against `J` are two-sidedly coupled (`Coupled`) along `LinkRel`, by one induction on
  the statement.
* **Linking theorems.** `ProbTriple.subst'` (time `T + (K - 1) · N`), `ProbTriple.subst`
  (time `K · T`), `ProbTriple.link` (sum worlds).
* **Logs and adversaries.** `Impl.record J q`: `J` with a per-port answer log that aborts
  when full, with the exact laws `trace_record` and `wpT_record`. An adversary's contract
  is `Stmt.AdvContract`: worst-case resources over every answer and almost-sure termination
  against every lossless oracle; `AdvContract.probTriple` and `AdvContract.probTriple_record`
  turn it into the triples the linking theorem consumes.
* **Replay determinism.** `Exec.next_query_eq`, `Exec.agree_of_answers`: same answers, same
  questions (from `Exec.coherent`).

Oracles stay computationally magic (D2): handler *code* is counted like any code, while the
oracles it calls cost one unit each.
-/

open scoped ENNReal

namespace Caliper

variable {ι κ μ σ ρ : Type} {w : ℕ}

/-! ## Handlers and substitution -/

/-- A macro handler: code over `ι` for each call site of a `κ` port, generated from the
call's destination and argument registers. -/
abbrev Handler (ι κ : Type) (w : ℕ) := κ → List Reg → List Reg → Stmt ι w

/-- The identity handler: a call stays a call. -/
def Handler.pass : Handler ι ι w := fun o dsts args => .query o dsts args

/-- Handle the two halves of a sum interface separately. -/
def Handler.sum (h₁ : Handler μ ι w) (h₂ : Handler μ κ w) : Handler μ (ι ⊕ κ) w
  | .inl o => h₁ o
  | .inr o => h₂ o

/-- **Substitution.** Replace every call site `dsts ← o(args)` by `h o dsts args`;
homomorphic elsewhere. -/
def Stmt.subst (h : Handler ι κ w) : Stmt κ w → Stmt ι w
  | .skip => .skip
  | .seq a b => .seq (a.subst h) (b.subst h)
  | .imm d v => .imm d v
  | .query o dsts args => h o dsts args
  | .mov d a => .mov d a
  | .un op d a => .un op d a
  | .bin op d a b => .bin op d a b
  | .memAlloc b n => .memAlloc b n
  | .memAllocI b n => .memAllocI b n
  | .memFree b => .memFree b
  | .memLen d b => .memLen d b
  | .memLoad d b i => .memLoad d b i
  | .memStore b i src => .memStore b i src
  | .memPush b src => .memPush b src
  | .memPop b => .memPop b
  | .ifNZ c a b => .ifNZ c (a.subst h) (b.subst h)
  | .whileNZ g c b => .whileNZ (g.subst h) c (b.subst h)

/-- **Linking.** Substitute handler code for the `κ` ports, keep the `ι` ports. -/
def Stmt.link (h : Handler ι κ w) (c : Stmt (ι ⊕ κ) w) : Stmt ι w :=
  c.subst (Handler.sum Handler.pass h)

@[simp] theorem Stmt.subst_query (h : Handler ι κ w) (o : κ) (dsts args : List Reg) :
    (Stmt.query o dsts args : Stmt κ w).subst h = h o dsts args := rfl

@[simp] theorem Stmt.subst_seq (h : Handler ι κ w) (a b : Stmt κ w) :
    (a ;; b).subst h = (a.subst h ;; b.subst h) := rfl

@[simp] theorem Stmt.subst_ifNZ (h : Handler ι κ w) (c : Reg) (a b : Stmt κ w) :
    (Stmt.ifNZ c a b).subst h = .ifNZ c (a.subst h) (b.subst h) := rfl

@[simp] theorem Stmt.subst_whileNZ (h : Handler ι κ w) (g : Stmt κ w) (c : Reg)
    (b : Stmt κ w) : (Stmt.whileNZ g c b).subst h = .whileNZ (g.subst h) c (b.subst h) := rfl

/-- Substituting calls for calls changes nothing. -/
@[simp] theorem Stmt.subst_pass (c : Stmt ι w) : c.subst Handler.pass = c := by
  induction c <;> simp_all [Stmt.subst, Handler.pass]

/-- Substitution after renaming is substitution along the composite. -/
theorem Stmt.subst_mapO (e : ι → κ) (h : Handler μ κ w) (c : Stmt ι w) :
    (c.mapO e).subst h = c.subst (fun o => h (e o)) := by
  induction c <;> simp_all [Stmt.subst, Stmt.mapO]

/-- Substitution is associative (the monad law): nested reductions compose. -/
theorem Stmt.subst_subst (h₁ : Handler κ μ w) (h₂ : Handler ι κ w) (c : Stmt μ w) :
    (c.subst h₁).subst h₂ = c.subst (fun o dsts args => (h₁ o dsts args).subst h₂) := by
  induction c <;> simp_all [Stmt.subst]

/-- Code that never calls a linked port is unchanged by linking. -/
@[simp] theorem Stmt.link_mapO_inl (h : Handler ι κ w) (c : Stmt ι w) :
    (c.mapO Sum.inl).link h = c := by
  rw [Stmt.link, Stmt.subst_mapO]
  exact Stmt.subst_pass c

/-- Linking the renamed adversary is substituting into it. -/
theorem Stmt.link_mapO_inr (h : Handler ι κ w) (c : Stmt κ w) :
    (c.mapO Sum.inr).link h = c.subst h := by
  rw [Stmt.link, Stmt.subst_mapO]; rfl

/-- Code without ports is unchanged by substitution, up to the trivial renaming. -/
theorem Stmt.subst_empty (h : Handler ι Empty w) (c : Stmt Empty w) :
    c.subst h = c.mapO Empty.elim := by
  induction c with
  | query o => exact o.elim
  | _ => simp_all [Stmt.subst, Stmt.mapO]

/-- Query-free code is unchanged by substitution, up to the trivial renaming. -/
theorem Stmt.subst_of_queryFree (h : Handler ι κ w) {c : Stmt κ w} (hq : c.QueryFree) :
    c.subst h = (c.toEmpty hq).mapO Empty.elim := by
  conv_lhs => rw [← Stmt.mapO_toEmpty hq]
  rw [Stmt.subst_mapO, Stmt.subst_empty]

@[simp] theorem Stmt.subst_stuck (h : Handler ι κ w) :
    (Stmt.stuck : Stmt κ w).subst h = Stmt.stuck := rfl

/-- Substitution commutes with loop unrolling (the loop case of the hard lemma). -/
theorem Stmt.subst_unroll (h : Handler ι κ w) (g b : Stmt κ w) (r : Reg) (n : ℕ) :
    (Stmt.unroll g r b n).subst h = Stmt.unroll (g.subst h) r (b.subst h) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Stmt.unroll, Stmt.loopStep, Stmt.subst, ih]

/-! ## Footprints -/

/-- The handler-private part of the machine: registers and buffers the linked code never
names. -/
structure Footprint where
  /-- Handler-private registers. -/
  reg : Reg → Prop
  /-- Handler-private buffers. -/
  buf : BufId → Prop

/-- The standard layout: the linked code lives below `nR` and `nB`, the handlers at and
above. -/
def Footprint.above (nR nB : ℕ) : Footprint := ⟨fun r => nR ≤ r, fun b => nB ≤ b⟩

instance (nR nB : ℕ) : DecidablePred (Footprint.above nR nB).reg :=
  fun r => inferInstanceAs (Decidable (nR ≤ r))

instance (nR nB : ℕ) : DecidablePred (Footprint.above nR nB).buf :=
  fun b => inferInstanceAs (Decidable (nB ≤ b))

namespace Footprint

variable (F : Footprint)

/-- Two states agree outside the footprint: registers, buffer contents and capacities. -/
def AgreeOff (s s' : State w) : Prop :=
  (∀ r, ¬ F.reg r → s.regs r = s'.regs r) ∧
    ∀ b, ¬ F.buf b → s.bufs b = s'.bufs b ∧ s.caps b = s'.caps b

/-- Two states agree on the footprint. -/
def AgreeOn (s s' : State w) : Prop :=
  (∀ r, F.reg r → s.regs r = s'.regs r) ∧
    ∀ b, F.buf b → s.bufs b = s'.bufs b ∧ s.caps b = s'.caps b

/-- A predicate or observable of the machine state that reads only the non-private part:
the pre- and postconditions of linked code. -/
def Blind {X : Type} (f : State w → X) : Prop := ∀ s s', F.AgreeOff s s' → f s = f s'

variable {F}

theorem AgreeOff.refl (s : State w) : F.AgreeOff s s :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem AgreeOff.symm {s s' : State w} (h : F.AgreeOff s s') : F.AgreeOff s' s :=
  ⟨fun r hr => (h.1 r hr).symm, fun b hb => ⟨(h.2 b hb).1.symm, (h.2 b hb).2.symm⟩⟩

theorem AgreeOff.trans {s₁ s₂ s₃ : State w} (h₁ : F.AgreeOff s₁ s₂) (h₂ : F.AgreeOff s₂ s₃) :
    F.AgreeOff s₁ s₃ :=
  ⟨fun r hr => (h₁.1 r hr).trans (h₂.1 r hr),
    fun b hb => ⟨(h₁.2 b hb).1.trans (h₂.2 b hb).1, (h₁.2 b hb).2.trans (h₂.2 b hb).2⟩⟩

theorem AgreeOn.refl (s : State w) : F.AgreeOn s s :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem AgreeOn.symm {s s' : State w} (h : F.AgreeOn s s') : F.AgreeOn s' s :=
  ⟨fun r hr => (h.1 r hr).symm, fun b hb => ⟨(h.2 b hb).1.symm, (h.2 b hb).2.symm⟩⟩

theorem AgreeOn.trans {s₁ s₂ s₃ : State w} (h₁ : F.AgreeOn s₁ s₂) (h₂ : F.AgreeOn s₂ s₃) :
    F.AgreeOn s₁ s₃ :=
  ⟨fun r hr => (h₁.1 r hr).trans (h₂.1 r hr),
    fun b hb => ⟨(h₁.2 b hb).1.trans (h₂.2 b hb).1, (h₁.2 b hb).2.trans (h₂.2 b hb).2⟩⟩

theorem AgreeOff.setReg {sa s : State w} (h : F.AgreeOff sa s) (d : Reg) {v v' : Word w}
    (hv : v = v') : F.AgreeOff (sa.setReg d v) (s.setReg d v') := by
  subst hv
  refine ⟨fun r hr => ?_, fun b hb => h.2 b hb⟩
  by_cases hrd : r = d
  · subst hrd; simp
  · simp [regs_setReg_ne _ _ hrd, h.1 r hr]

theorem AgreeOff.setBuf {sa s : State w} (h : F.AgreeOff sa s) (b : BufId)
    {a a' : Array (Word w)} (ha : a = a') : F.AgreeOff (sa.setBuf b a) (s.setBuf b a') := by
  subst ha
  refine ⟨fun r hr => h.1 r hr, fun b' hb' => ?_⟩
  by_cases hbb : b' = b
  · subst hbb; simp [(h.2 _ hb').2]
  · simp [bufs_setBuf_ne _ _ hbb, (h.2 _ hb').1, (h.2 _ hb').2]

theorem AgreeOff.allocBuf {sa s : State w} (h : F.AgreeOff sa s) (b : BufId) {n n' : ℕ}
    (hn : n = n') : F.AgreeOff (sa.allocBuf b n) (s.allocBuf b n') := by
  subst hn
  refine ⟨fun r hr => h.1 r hr, fun b' hb' => ?_⟩
  by_cases hbb : b' = b
  · subst hbb; simp
  · simp [bufs_allocBuf_ne _ _ hbb, caps_allocBuf_ne _ _ hbb, (h.2 _ hb').1, (h.2 _ hb').2]

theorem agreeOn_setReg {s : State w} {d : Reg} (hd : ¬ F.reg d) (v : Word w) :
    F.AgreeOn s (s.setReg d v) :=
  ⟨fun r hr => by
    have hne : r ≠ d := fun h => hd (h ▸ hr)
    rw [regs_setReg_ne _ _ hne], fun _ _ => ⟨rfl, rfl⟩⟩

theorem agreeOn_setBuf {s : State w} {b : BufId} (hb : ¬ F.buf b) (a : Array (Word w)) :
    F.AgreeOn s (s.setBuf b a) :=
  ⟨fun _ _ => rfl, fun b' hb' => by
    have hne : b' ≠ b := fun h => hb (h ▸ hb')
    rw [bufs_setBuf_ne _ _ hne]; exact ⟨rfl, rfl⟩⟩

theorem agreeOn_allocBuf {s : State w} {b : BufId} (hb : ¬ F.buf b) (n : ℕ) :
    F.AgreeOn s (s.allocBuf b n) :=
  ⟨fun _ _ => rfl, fun b' hb' => by
    have hne : b' ≠ b := fun h => hb (h ▸ hb')
    rw [bufs_allocBuf_ne _ _ hne, caps_allocBuf_ne _ _ hne]; exact ⟨rfl, rfl⟩⟩

theorem agreeOn_setRegs {s : State w} {ds : List Reg} (hd : ∀ r ∈ ds, ¬ F.reg r)
    (vs : List (Word w)) : F.AgreeOn s (s.setRegs ds vs) :=
  ⟨fun r hr => (regs_setRegs_of_not_mem _ _ fun hm => hd r hm hr).symm,
    fun _ _ => by rw [bufs_setRegs, caps_setRegs]; exact ⟨rfl, rfl⟩⟩

end Footprint

/-! ## Avoiding the footprint -/

/-- `c.Avoids F`: no register and no buffer that `c` names (reached or not, read or
written, call sites included) is handler-private. Decidable for decidable footprints. -/
def Stmt.Avoids (F : Footprint) : Stmt ι w → Prop
  | .skip => True
  | .seq a b => a.Avoids F ∧ b.Avoids F
  | .imm d _ => ¬ F.reg d
  | .query _ dsts args => (∀ r ∈ dsts, ¬ F.reg r) ∧ ∀ r ∈ args, ¬ F.reg r
  | .mov d a => ¬ F.reg d ∧ ¬ F.reg a
  | .un _ d a => ¬ F.reg d ∧ ¬ F.reg a
  | .bin _ d a b => ¬ F.reg d ∧ ¬ F.reg a ∧ ¬ F.reg b
  | .memAlloc b n => ¬ F.buf b ∧ ¬ F.reg n
  | .memAllocI b _ => ¬ F.buf b
  | .memFree b => ¬ F.buf b
  | .memLen d b => ¬ F.reg d ∧ ¬ F.buf b
  | .memLoad d b i => ¬ F.reg d ∧ ¬ F.buf b ∧ ¬ F.reg i
  | .memStore b i src => ¬ F.buf b ∧ ¬ F.reg i ∧ ¬ F.reg src
  | .memPush b src => ¬ F.buf b ∧ ¬ F.reg src
  | .memPop b => ¬ F.buf b
  | .ifNZ c a b => ¬ F.reg c ∧ a.Avoids F ∧ b.Avoids F
  | .whileNZ g c b => g.Avoids F ∧ ¬ F.reg c ∧ b.Avoids F

instance instDecidableAvoids (F : Footprint) [DecidablePred F.reg] [DecidablePred F.buf] :
    ∀ c : Stmt ι w, Decidable (c.Avoids F)
  | .skip => inferInstanceAs (Decidable True)
  | .seq a b =>
    have := instDecidableAvoids F a
    have := instDecidableAvoids F b
    inferInstanceAs (Decidable (_ ∧ _))
  | .ifNZ _ a b =>
    have := instDecidableAvoids F a
    have := instDecidableAvoids F b
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .whileNZ a _ b =>
    have := instDecidableAvoids F a
    have := instDecidableAvoids F b
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .imm .. => inferInstanceAs (Decidable (¬ _))
  | .query .. => inferInstanceAs (Decidable (_ ∧ _))
  | .mov .. => inferInstanceAs (Decidable (_ ∧ _))
  | .un .. => inferInstanceAs (Decidable (_ ∧ _))
  | .bin .. => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .memAlloc .. => inferInstanceAs (Decidable (_ ∧ _))
  | .memAllocI .. => inferInstanceAs (Decidable (¬ _))
  | .memFree .. => inferInstanceAs (Decidable (¬ _))
  | .memLen .. => inferInstanceAs (Decidable (_ ∧ _))
  | .memLoad .. => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .memStore .. => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .memPush .. => inferInstanceAs (Decidable (_ ∧ _))
  | .memPop .. => inferInstanceAs (Decidable (¬ _))

@[simp] theorem Stmt.avoids_mapO (F : Footprint) (e : ι → κ) (c : Stmt ι w) :
    (c.mapO e).Avoids F ↔ c.Avoids F := by
  induction c <;> simp_all [Stmt.mapO, Stmt.Avoids]

example : (Stmt.seq (.query TapeOp.rand [3] []) (.bin .add 4 3 3) : Stmt TapeOp 8).Avoids
    (Footprint.above 5 2) := by decide

example : ¬ (Stmt.mov 7 1 : Stmt TapeOp 8).Avoids (Footprint.above 5 2) := by decide

/-! ## Query-free code is blind to the footprint -/

section transfer

variable {S : OSpec ι} {C : CostModel} {F : Footprint}

/-- **Non-interference for query-free code.** A run of query-free code that avoids the
footprint, started instead from a state agreeing off the footprint, has a run with the same
time, net and peak, ending in a state that agrees off the footprint; the run leaves the
private part alone. -/
theorem Exec.transfer {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (he : Exec S C c s τ s' t d p) (hc : c.Avoids F) (hq : c.QueryFree) {sa : State w}
    (hsa : F.AgreeOff sa s) :
    ∃ sa', Exec S C c sa τ sa' t d p ∧ F.AgreeOff sa' s' ∧ F.AgreeOn s s' := by
  induction he generalizing sa with
  | skip => exact ⟨sa, .skip, hsa, .refl _⟩
  | imm => exact ⟨_, .imm, hsa.setReg _ rfl, Footprint.agreeOn_setReg hc _⟩
  | mov => exact ⟨_, .mov, hsa.setReg _ (hsa.1 _ hc.2), Footprint.agreeOn_setReg hc.1 _⟩
  | un => exact ⟨_, .un, hsa.setReg _ (by rw [hsa.1 _ hc.2]), Footprint.agreeOn_setReg hc.1 _⟩
  | bin =>
    exact ⟨_, .bin, hsa.setReg _ (by rw [hsa.1 _ hc.2.1, hsa.1 _ hc.2.2]),
      Footprint.agreeOn_setReg hc.1 _⟩
  | @memAlloc b n s =>
    have e := Exec.memAlloc (S := S) (C := C) (b := b) (n := n) (s := sa)
    rw [hsa.1 n hc.2, (hsa.2 b hc.1).2] at e
    exact ⟨_, e, hsa.allocBuf b rfl, Footprint.agreeOn_allocBuf hc.1 _⟩
  | @memAllocI b n s =>
    have e := Exec.memAllocI (S := S) (C := C) (b := b) (n := n) (s := sa)
    rw [(hsa.2 b hc).2] at e
    exact ⟨_, e, hsa.allocBuf b rfl, Footprint.agreeOn_allocBuf hc _⟩
  | @memFree b s =>
    have e := Exec.memFree (S := S) (C := C) (b := b) (s := sa)
    rw [(hsa.2 b hc).2] at e
    exact ⟨_, e, hsa.allocBuf b rfl, Footprint.agreeOn_allocBuf hc _⟩
  | memLen =>
    exact ⟨_, .memLen, hsa.setReg _ (by rw [(hsa.2 _ hc.2).1]), Footprint.agreeOn_setReg hc.1 _⟩
  | @memLoad r b i s hlt =>
    have hb := (hsa.2 b hc.2.1).1
    have hi := hsa.1 i hc.2.2
    have hlt' : (sa.regs i).toNat < (sa.bufs b).size := by rw [hb, hi]; exact hlt
    exact ⟨_, .memLoad hlt', hsa.setReg r (by simp only [hb, hi]),
      Footprint.agreeOn_setReg hc.1 _⟩
  | @memStore b i src s hlt =>
    have hb := (hsa.2 b hc.1).1
    have hi := hsa.1 i hc.2.1
    have hs := hsa.1 src hc.2.2
    have hlt' : (sa.regs i).toNat < (sa.bufs b).size := by rw [hb, hi]; exact hlt
    exact ⟨_, .memStore hlt', hsa.setBuf b (by simp only [hb, hi, hs]),
      Footprint.agreeOn_setBuf hc.1 _⟩
  | @memPush b src s hlt =>
    have hb := hsa.2 b hc.1
    have hs := hsa.1 src hc.2
    have hlt' : (sa.bufs b).size < sa.caps b := by rw [hb.1, hb.2]; exact hlt
    exact ⟨_, .memPush hlt', hsa.setBuf b (by rw [hb.1, hs]), Footprint.agreeOn_setBuf hc.1 _⟩
  | memPop =>
    exact ⟨_, .memPop, hsa.setBuf _ (by rw [(hsa.2 _ hc).1]), Footprint.agreeOn_setBuf hc _⟩
  | query => exact hq.elim
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨sa₁, e₁, h₁, o₁⟩ := ih₁ hc.1 hq.1 hsa
    obtain ⟨sa₂, e₂, h₂, o₂⟩ := ih₂ hc.2 hq.2 h₁
    exact ⟨sa₂, .seq e₁ e₂, h₂, o₁.trans o₂⟩
  | ifNZ_true hz _ ih =>
    obtain ⟨sa₁, e₁, h₁, o₁⟩ := ih hc.2.1 hq.1 hsa
    exact ⟨sa₁, .ifNZ_true (by rw [hsa.1 _ hc.1]; exact hz) e₁, h₁, o₁⟩
  | ifNZ_false hz _ ih =>
    obtain ⟨sa₁, e₁, h₁, o₁⟩ := ih hc.2.2 hq.2 hsa
    exact ⟨sa₁, .ifNZ_false (by rw [hsa.1 _ hc.1]; exact hz) e₁, h₁, o₁⟩
  | while_done _ hz ih =>
    obtain ⟨sa₁, e₁, h₁, o₁⟩ := ih hc.1 hq.1 hsa
    exact ⟨sa₁, .while_done e₁ (by rw [h₁.1 _ hc.2.1]; exact hz), h₁, o₁⟩
  | while_step _ hnz _ _ ihg ihb ihl =>
    obtain ⟨sa₁, e₁, h₁, o₁⟩ := ihg hc.1 hq.1 hsa
    obtain ⟨sa₂, e₂, h₂, o₂⟩ := ihb hc.2.2 hq.2 h₁
    obtain ⟨sa₃, e₃, h₃, o₃⟩ := ihl hc hq h₂
    exact ⟨sa₃, .while_step e₁ (by rw [h₁.1 _ hc.2.1]; exact hnz) e₂ e₃, h₃,
      o₁.trans (o₂.trans o₃)⟩

/-- **Transfer across worlds** for port-free code, renamed into two different interfaces:
the leaf case of the simulations. -/
theorem Exec.transfer_empty {SJ : OSpec κ} {c : Stmt Empty w} (hc : c.Avoids F)
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (he : Exec S C (c.mapO Empty.elim) s τ s' t d p) {sa : State w} (hsa : F.AgreeOff sa s) :
    τ = [] ∧ ∃ sa', Exec SJ C (c.mapO Empty.elim) sa [] sa' t d p ∧ F.AgreeOff sa' s' ∧
      F.AgreeOn s s' := by
  have hq : (c.mapO (Empty.elim : Empty → ι)).QueryFree := by
    rw [Stmt.QueryFree, Stmt.usesOnly_mapO]; exact Stmt.queryFree_of_empty c
  have hτ := he.transcript_nil_of_queryFree hq
  subst hτ
  have e₀ := he.of_mapO_nil OSpec.empty
  obtain ⟨sa', e, h₁, h₂⟩ := e₀.transfer hc (Stmt.queryFree_of_empty c) hsa
  exact ⟨rfl, sa', e.mapO_nil Empty.elim SJ, h₁, h₂⟩

end transfer

/-! ## Call sites and the sure half of an implementation -/

/-- A call site of the linked code: well-shaped for `SJ`, naming no handler-private
register. `Stmt.WellArity` and `Stmt.Avoids` give it at every call site. -/
def CallSite (F : Footprint) (SJ : OSpec κ) (k : κ) (dsts args : List Reg) : Prop :=
  args.length = SJ.dom k ∧ dsts.length = SJ.cod k ∧ dsts.Nodup ∧
    (∀ r ∈ dsts, ¬ F.reg r) ∧ ∀ r ∈ args, ¬ F.reg r

/-- **The sure half of an implementation** (every answer of the handler's own oracles): at
every call site the expansion writes, outside the footprint, only the destinations, touches
only private buffers, and each terminating run from the handler invariant `Inv`
re-establishes it, takes at most `K` time, is memory-neutral and peaks at most `Mh`. `Inv`
reads only the private part. -/
structure HandlerSafe (S : OSpec ι) (C : CostModel) (SJ : OSpec κ) (h : Handler ι κ w)
    (F : Footprint) (Inv : State w → Prop) (K Mh : ℕ) : Prop where
  /-- The invariant reads only the private part. -/
  inv_local : ∀ s s', F.AgreeOn s s' → Inv s → Inv s'
  /-- Outside the footprint, the expansion writes only its destinations. -/
  writes : ∀ k dsts args, CallSite F SJ k dsts args →
    ∀ r, ¬ F.reg r → (h k dsts args).Writes r → r ∈ dsts
  /-- It touches only private buffers. -/
  touches : ∀ k dsts args, CallSite F SJ k dsts args →
    ∀ b, (h k dsts args).Touches b → F.buf b
  /-- Every terminating run from `Inv`, against every answer, keeps `Inv`, takes at most
  `K`, is memory-neutral and peaks at most `Mh`. -/
  safe : ∀ k dsts args, CallSite F SJ k dsts args → ∀ s τ s' t d p, Inv s →
    Exec S C (h k dsts args) s τ s' t d p → Inv s' ∧ t ≤ K ∧ d = 0 ∧ p ≤ Mh

/-- Writing a state's own values back into distinct destinations reproduces them. -/
theorem regs_setRegs_map_self (s s' : State w) {ds : List Reg} (hn : ds.Nodup) {r : Reg}
    (hr : r ∈ ds) : (s.setRegs ds (ds.map s'.regs)).regs r = s'.regs r := by
  induction ds generalizing s with
  | nil => cases hr
  | cons d ds ih =>
    simp only [List.nodup_cons] at hn
    simp only [List.map_cons, setRegs_cons]
    by_cases hrd : r = d
    · subst hrd
      rw [regs_setRegs_of_not_mem _ _ hn.1, regs_setReg_self]
    · exact ih _ hn.2 ((List.mem_cons.mp hr).resolve_left hrd)

/-- Reading the destinations back after writing distinct destinations. -/
theorem map_regs_setRegs (s : State w) {ds : List Reg} {vs : List (Word w)} (hn : ds.Nodup)
    (hl : ds.length = vs.length) : ds.map (s.setRegs ds vs).regs = vs := by
  induction ds generalizing s vs with
  | nil => cases vs with
    | nil => rfl
    | cons => simp at hl
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.nodup_cons] at hn
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.map_cons, setRegs_cons]
      rw [regs_setRegs_of_not_mem _ _ hn.1, regs_setReg_self, ih _ hn.2 hl]

/-- No reservation and no release anywhere. -/
def Stmt.CapFree : Stmt ι w → Prop
  | .seq a b | .ifNZ _ a b | .whileNZ a _ b => a.CapFree ∧ b.CapFree
  | .memAlloc .. | .memAllocI .. | .memFree .. => False
  | _ => True

/-- Code that never reserves or releases is memory-neutral, with zero peak: the usual way
to discharge the memory half of `HandlerSafe.safe`. -/
theorem Exec.net_eq_zero_of_capFree {S : OSpec ι} {C : CostModel} {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hc : c.CapFree) : d = 0 ∧ p = 0 := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := ih₁ hc.1
    obtain ⟨rfl, rfl⟩ := ih₂ hc.2
    simp
  | memAlloc | memAllocI | memFree => exact hc.elim
  | ifNZ_true _ _ ih => exact ih hc.1
  | ifNZ_false _ _ ih => exact ih hc.2
  | while_done _ _ ihg => exact ihg hc.1
  | while_step _ _ _ _ ihg ihb ihl =>
    obtain ⟨rfl, rfl⟩ := ihg hc.1
    obtain ⟨rfl, rfl⟩ := ihb hc.2
    obtain ⟨rfl, rfl⟩ := ihl hc
    simp
  | _ => exact ⟨rfl, rfl⟩

/-- Code that never reserves or releases keeps every capacity. -/
theorem Exec.caps_eq_of_capFree {S : OSpec ι} {C : CostModel} {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hc : c.CapFree) : s'.caps = s.caps := by
  induction h with
  | seq _ _ ih₁ ih₂ => rw [ih₂ hc.2, ih₁ hc.1]
  | memAlloc | memAllocI | memFree => exact hc.elim
  | ifNZ_true _ _ ih => exact ih hc.1
  | ifNZ_false _ _ ih => exact ih hc.2
  | while_done _ _ ihg => exact ihg hc.1
  | while_step _ _ _ _ ihg ihb ihl => rw [ihl hc, ihb hc.2, ihg hc.1]
  | _ => simp

/-- Strengthen the invariant of a handler that is safe from every state. -/
theorem HandlerSafe.withInv {S : OSpec ι} {C : CostModel} {SJ : OSpec κ}
    {h : Handler ι κ w} {F : Footprint} {K Mh : ℕ} {Inv : State w → Prop}
    (hh : HandlerSafe S C SJ h F (fun _ => True) K Mh)
    (hl : ∀ s s', F.AgreeOn s s' → Inv s → Inv s')
    (hp : ∀ k dsts args, CallSite F SJ k dsts args → ∀ s τ s' t d p, Inv s →
      Exec S C (h k dsts args) s τ s' t d p → Inv s') :
    HandlerSafe S C SJ h F Inv K Mh where
  inv_local := hl
  writes := hh.writes
  touches := hh.touches
  safe k dsts args cs s τ s' t d p hs he :=
    ⟨hp k dsts args cs s τ s' t d p hs he, (hh.safe k dsts args cs s τ s' t d p trivial he).2⟩

/-! ## Ghost tracking along the abstract transcript -/

/-- A per-call relation threaded along a transcript: `Steps step x τ y` when each
interaction of `τ` steps the ghost from the previous value to the next. -/
inductive Steps {X : Type} (step : X → Query κ w → X → Prop) : X → Transcript κ w → X → Prop
  | nil (x : X) : Steps step x [] x
  | cons {x y z : X} {q : Query κ w} {τ : Transcript κ w} :
      step x q y → Steps step y τ z → Steps step x (q :: τ) z

theorem Steps.append {X : Type} {step : X → Query κ w → X → Prop} {x y z : X}
    {τ₁ τ₂ : Transcript κ w} (h₁ : Steps step x τ₁ y) (h₂ : Steps step y τ₂ z) :
    Steps step x (τ₁ ++ τ₂) z := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem Steps.split {X : Type} {step : X → Query κ w → X → Prop} {x z : X}
    {τ₁ τ₂ : Transcript κ w} (h : Steps step x (τ₁ ++ τ₂) z) :
    ∃ y, Steps step x τ₁ y ∧ Steps step y τ₂ z := by
  induction τ₁ generalizing x with
  | nil => exact ⟨x, .nil x, h⟩
  | cons q τ ih =>
    cases h with
    | cons hs ht =>
      obtain ⟨y, h₁, h₂⟩ := ih ht
      exact ⟨y, .cons hs h₁, h₂⟩

/-- **The handler keeps a ghost in step.** `β` reads only the private part, and each
expansion from `Inv` moves it along `step`, given the abstract interaction (the port, the
argument words, the answer the expansion leaves in the destinations). -/
def HandlerTracks {X : Type} (S : OSpec ι) (C : CostModel) (SJ : OSpec κ) (h : Handler ι κ w)
    (F : Footprint) (Inv : State w → Prop) (β : State w → X)
    (step : X → Query κ w → X → Prop) : Prop :=
  (∀ s s', F.AgreeOn s s' → β s = β s') ∧
    ∀ k dsts args, CallSite F SJ k dsts args → ∀ s τ s' t d p, Inv s →
      Exec S C (h k dsts args) s τ s' t d p →
        step (β s) ⟨k, args.map s.regs, dsts.map s'.regs⟩ (β s')

/-- Every handler tracks the trivial ghost. -/
theorem HandlerTracks.trivial (S : OSpec ι) (C : CostModel) (SJ : OSpec κ) (h : Handler ι κ w)
    (F : Footprint) (Inv : State w → Prop) :
    HandlerTracks S C SJ h F Inv (fun _ => ()) (fun _ _ _ => True) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => True.intro⟩

/-! ## Run-level simulation -/

section sim

variable {S : OSpec ι} {SJ : OSpec κ} {C : CostModel} {h : Handler ι κ w} {F : Footprint}
  {Inv : State w → Prop} {K Mh : ℕ}

/-- After one expansion, the abstract call's result state (the answers being what the
expansion left in `dsts`) agrees with the concrete state off the footprint. -/
theorem HandlerSafe.agreeOff_call (hh : HandlerSafe S C SJ h F Inv K Mh) {k : κ}
    {dsts args : List Reg} (cs : CallSite F SJ k dsts args) {s sa s' : State w}
    (hsa : F.AgreeOff sa s) {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (he : Exec S C (h k dsts args) s τ s' t d p) :
    F.AgreeOff (sa.setRegs dsts (dsts.map s'.regs)) s' := by
  refine ⟨fun r hr => ?_, fun b hb => ?_⟩
  · by_cases hrd : r ∈ dsts
    · exact regs_setRegs_map_self _ _ cs.2.2.1 hrd
    · rw [regs_setRegs_of_not_mem _ _ hrd, hsa.1 r hr,
        he.frame_reg fun hwr => hrd (hh.writes k dsts args cs r hr hwr)]
  · have hnt : ¬ (h k dsts args).Touches b := fun ht => hb (hh.touches k dsts args cs b ht)
    rw [bufs_setRegs, caps_setRegs, (hsa.2 b hb).1, (hsa.2 b hb).2, he.frame_buf hnt,
      he.frame_cap hnt]
    exact ⟨rfl, rfl⟩

/-- The leaf case of `Exec.subst_sim_track`. -/
private theorem subst_sim_leaf {X : Type} {β : State w → X} {step : X → Query κ w → X → Prop}
    (hh : HandlerSafe S C SJ h F Inv K Mh) (hβ : ∀ s s', F.AgreeOn s s' → β s = β s')
    {c : Stmt Empty w} (hc : c.Avoids F) {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (he : Exec S C (c.mapO Empty.elim) s τ s' t d p) (hI : Inv s) {sa : State w}
    (hsa : F.AgreeOff sa s) :
    ∃ τa sa' ta pa, Exec SJ C (c.mapO Empty.elim) sa τa sa' ta d pa ∧ F.AgreeOff sa' s' ∧
      Inv s' ∧ t ≤ ta + (K - 1) * τa.length ∧ p ≤ pa + Mh ∧ Steps step (β s) τa (β s') := by
  obtain ⟨-, sa', e, hag, hon⟩ := Exec.transfer_empty (SJ := SJ) hc he hsa
  refine ⟨[], sa', t, p, e, hag, hh.inv_local _ _ hon hI, by simp, by omega, ?_⟩
  rw [hβ _ _ hon]; exact .nil _

/-- **Backward simulation, run level, with a tracked ghost.** Every terminating run of the
linked code `c.subst h` from a state satisfying the handler invariant projects to a run of
`c` itself, from any start `sa` agreeing with the concrete start off the footprint. The
projected run has the same net memory, ends in a state agreeing off the footprint, pays at
most `K - 1` less per call and peaks at most `Mh` lower; the invariant holds at the end; the
ghost `β` steps along the abstract transcript. The abstract answers are what the handler
left in the destination registers. -/
theorem Exec.subst_sim_track {X : Type} {β : State w → X} {step : X → Query κ w → X → Prop}
    (hh : HandlerSafe S C SJ h F Inv K Mh) (ht : HandlerTracks S C SJ h F Inv β step)
    {c : Stmt κ w} (hc : c.Avoids F) (hw : c.WellArity SJ) {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (he : Exec S C (c.subst h) s τ s' t d p)
    (hI : Inv s) {sa : State w} (hsa : F.AgreeOff sa s) :
    ∃ τa sa' ta pa, Exec SJ C c sa τa sa' ta d pa ∧ F.AgreeOff sa' s' ∧ Inv s' ∧
      t ≤ ta + (K - 1) * τa.length ∧ p ≤ pa + Mh ∧ Steps step (β s) τa (β s') := by
  induction c generalizing s s' τ t d p sa with
  | skip => exact subst_sim_leaf (c := .skip) hh ht.1 hc he hI hsa
  | imm r v => exact subst_sim_leaf (c := .imm r v) hh ht.1 hc he hI hsa
  | mov r a => exact subst_sim_leaf (c := .mov r a) hh ht.1 hc he hI hsa
  | un op r a => exact subst_sim_leaf (c := .un op r a) hh ht.1 hc he hI hsa
  | bin op r a b => exact subst_sim_leaf (c := .bin op r a b) hh ht.1 hc he hI hsa
  | memAlloc b n => exact subst_sim_leaf (c := .memAlloc b n) hh ht.1 hc he hI hsa
  | memAllocI b n => exact subst_sim_leaf (c := .memAllocI b n) hh ht.1 hc he hI hsa
  | memFree b => exact subst_sim_leaf (c := .memFree b) hh ht.1 hc he hI hsa
  | memLen r b => exact subst_sim_leaf (c := .memLen r b) hh ht.1 hc he hI hsa
  | memLoad r b i => exact subst_sim_leaf (c := .memLoad r b i) hh ht.1 hc he hI hsa
  | memStore b i src => exact subst_sim_leaf (c := .memStore b i src) hh ht.1 hc he hI hsa
  | memPush b src => exact subst_sim_leaf (c := .memPush b src) hh ht.1 hc he hI hsa
  | memPop b => exact subst_sim_leaf (c := .memPop b) hh ht.1 hc he hI hsa
  | query k dsts args =>
    obtain ⟨ha, hd, hn⟩ := hw
    have cs : CallSite F SJ k dsts args := ⟨ha, hd, hn, hc.1, hc.2⟩
    obtain ⟨hI', ht', rfl, hp⟩ := hh.safe k dsts args cs s τ s' t d p hI he
    have hans : (dsts.map s'.regs).length = SJ.cod k := by simpa using hd
    have hargs : args.map sa.regs = args.map s.regs :=
      List.map_congr_left fun r hr => hsa.1 r (hc.2 r hr)
    refine ⟨_, _, _, 0, Exec.query (s := sa) ha hd hn hans, hh.agreeOff_call cs hsa he,
      hI', by simp; omega, by omega, ?_⟩
    rw [hargs]
    exact .cons (ht.2 k dsts args cs s τ s' t 0 p hI he) (.nil _)
  | seq a b iha ihb =>
    cases he with
    | seq h₁ h₂ =>
      obtain ⟨τ₁, sa₁, ta₁, pa₁, e₁, hag₁, hI₁, ht₁, hp₁, hs₁⟩ := iha hc.1 hw.1 h₁ hI hsa
      obtain ⟨τ₂, sa₂, ta₂, pa₂, e₂, hag₂, hI₂, ht₂, hp₂, hs₂⟩ := ihb hc.2 hw.2 h₂ hI₁ hag₁
      refine ⟨_, _, _, _, .seq e₁ e₂, hag₂, hI₂, ?_, ?_, hs₁.append hs₂⟩
      · rw [List.length_append, Nat.mul_add]; omega
      · omega
  | ifNZ r a b iha ihb =>
    have hr := hsa.1 r hc.1
    cases he with
    | ifNZ_true hz h' =>
      obtain ⟨τ₁, sa₁, ta₁, pa₁, e₁, hag₁, hI₁, ht₁, hp₁, hs₁⟩ := iha hc.2.1 hw.1 h' hI hsa
      exact ⟨_, _, _, _, .ifNZ_true (by rw [hr]; exact hz) e₁, hag₁, hI₁, by omega, hp₁, hs₁⟩
    | ifNZ_false hz h' =>
      obtain ⟨τ₁, sa₁, ta₁, pa₁, e₁, hag₁, hI₁, ht₁, hp₁, hs₁⟩ := ihb hc.2.2 hw.2 h' hI hsa
      exact ⟨_, _, _, _, .ifNZ_false (by rw [hr]; exact hz) e₁, hag₁, hI₁, by omega, hp₁, hs₁⟩
  | whileNZ g r b ihg ihb =>
    obtain ⟨hcg, hcr, hcb⟩ := hc
    obtain ⟨hwg, hwb⟩ := hw
    change Exec S C (.whileNZ (g.subst h) r (b.subst h)) s τ s' t d p at he
    generalize hW : (Stmt.whileNZ (g.subst h) r (b.subst h) : Stmt ι w) = W at he
    revert hI hsa hW
    induction he generalizing sa with
    | while_done hg hz =>
      intro hI hsa hW
      simp only [Stmt.whileNZ.injEq] at hW
      obtain ⟨rfl, rfl, rfl⟩ := hW
      obtain ⟨τ₁, sa₁, ta₁, pa₁, e₁, hag₁, hI₁, ht₁, hp₁, hs₁⟩ := ihg hcg hwg hg hI hsa
      exact ⟨_, _, _, _, .while_done e₁ (by rw [hag₁.1 _ hcr]; exact hz), hag₁, hI₁, by omega,
        hp₁, hs₁⟩
    | while_step hg hnz hb' _ _ _ ihl =>
      intro hI hsa hW
      simp only [Stmt.whileNZ.injEq] at hW
      obtain ⟨rfl, rfl, rfl⟩ := hW
      obtain ⟨τ₁, sa₁, ta₁, pa₁, e₁, hag₁, hI₁, ht₁, hp₁, hs₁⟩ := ihg hcg hwg hg hI hsa
      obtain ⟨τ₂, sa₂, ta₂, pa₂, e₂, hag₂, hI₂, ht₂, hp₂, hs₂⟩ := ihb hcb hwb hb' hI₁ hag₁
      obtain ⟨τ₃, sa₃, ta₃, pa₃, e₃, hag₃, hI₃, ht₃, hp₃, hs₃⟩ := ihl hI₂ hag₂ rfl
      refine ⟨_, _, _, _, .while_step e₁ (by rw [hag₁.1 _ hcr]; exact hnz) e₂ e₃, hag₃, hI₃,
        ?_, by omega, (hs₁.append hs₂).append hs₃⟩
      simp only [List.length_append, Nat.mul_add] at *
      omega
    | _ => intro _ _ hW; cases hW

/-- **Backward simulation, run level** (`Exec.subst_sim_track` without a ghost). -/
theorem Exec.subst_sim (hh : HandlerSafe S C SJ h F Inv K Mh) {c : Stmt κ w}
    (hc : c.Avoids F) (hw : c.WellArity SJ) {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (he : Exec S C (c.subst h) s τ s' t d p) (hI : Inv s)
    {sa : State w} (hsa : F.AgreeOff sa s) :
    ∃ τa sa' ta pa, Exec SJ C c sa τa sa' ta d pa ∧ F.AgreeOff sa' s' ∧ Inv s' ∧
      t ≤ ta + (K - 1) * τa.length ∧ p ≤ pa + Mh := by
  obtain ⟨τa, sa', ta, pa, e, h₁, h₂, h₃, h₄, -⟩ :=
    Exec.subst_sim_track hh (HandlerTracks.trivial S C SJ h F Inv) hc hw he hI hsa
  exact ⟨τa, sa', ta, pa, e, h₁, h₂, h₃, h₄⟩

end sim

/-! ## Worst-case resources -/

/-- **Worst-case resources over every answer**: every terminating run from `P` takes at most
`T`, with net memory at most `D` and peak at most `M`. Implementation-free, so it holds
against every oracle an extractor links, replaying ones included: the adversary's contract. -/
def Stmt.Bound (S : OSpec ι) (C : CostModel) (P : State w → Prop) (c : Stmt ι w)
    (T : ℕ) (D M : ℤ) : Prop :=
  ∀ s τ s' t d p, P s → Exec S C c s τ s' t d p → t ≤ T ∧ d ≤ D ∧ p ≤ M

/-- **Worst-case transfer through linking.** Code of worst-case time `T` makes at most `T`
calls (each costs 1); each becomes at most `K`. Net memory is unchanged, the peak gains the
handler's scratch. -/
theorem Stmt.Bound.subst {S : OSpec ι} {SJ : OSpec κ} {C : CostModel} {h : Handler ι κ w}
    {F : Footprint} {Inv : State w → Prop} {K Mh : ℕ} (hh : HandlerSafe S C SJ h F Inv K Mh)
    {c : Stmt κ w} (hc : c.Avoids F) (hw : c.WellArity SJ) (hK : 1 ≤ K)
    {P : State w → Prop} {T : ℕ} {D M : ℤ} (hB : c.Bound SJ C P T D M) :
    (c.subst h).Bound S C (fun s => Inv s ∧ P s) (K * T) D (M + Mh) := by
  rintro s τ s' t d p ⟨hI, hP⟩ he
  obtain ⟨τa, sa', ta, pa, ea, -, -, ht, hp⟩ :=
    Exec.subst_sim hh hc hw he hI (Footprint.AgreeOff.refl s)
  obtain ⟨h1, hd, hm⟩ := hB s τa sa' ta d pa hP ea
  have h2 : τa.length ≤ ta := ea.length_le_time
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have h3 : k * τa.length ≤ k * T := Nat.mul_le_mul_left _ (h2.trans h1)
  simp only [Nat.add_sub_cancel] at ht
  refine ⟨?_, hd, by omega⟩
  rw [Nat.add_mul, one_mul]
  omega

theorem Stmt.Bound.mono {S : OSpec ι} {C : CostModel} {P P' : State w → Prop} {c : Stmt ι w}
    {T T' : ℕ} {D D' M M' : ℤ} (h : c.Bound S C P T D M) (hP : ∀ s, P' s → P s)
    (hT : T ≤ T') (hD : D ≤ D') (hM : M ≤ M') : c.Bound S C P' T' D' M' := by
  intro s τ s' t d p hs he
  obtain ⟨h1, h2, h3⟩ := h s τ s' t d p (hP s hs) he
  exact ⟨h1.trans hT, h2.trans hD, h3.trans hM⟩

/-! ## Replay determinism -/

section replay

variable {S : OSpec ι} {C : CostModel}

/-- Coherence at a common prefix: after the same `j` interactions, two runs of the same
program from the same state ask the same next question. -/
theorem Exec.next_query_eq {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂) {j : ℕ}
    (hj₁ : j < τ₁.length) (hj₂ : j < τ₂.length) (ht : τ₁.take j = τ₂.take j) :
    τ₁[j].o = τ₂[j].o ∧ τ₁[j].arg = τ₂[j].arg := by
  have hc := h₁.coherent h₂ (τ₁.take j) (τ₁.drop j) (τ₂.drop j)
    (List.take_append_drop j τ₁).symm (by rw [ht]; exact (List.take_append_drop j τ₂).symm)
  rw [List.drop_eq_getElem_cons hj₁, List.drop_eq_getElem_cons hj₂] at hc
  rcases hc with ⟨h0, -⟩ | ⟨q₁, q₂, ρ₁', ρ₂', e₁, e₂, ho, ha⟩
  · cases h0
  · simp only [List.cons.injEq] at e₁ e₂
    rw [e₁.1, e₂.1]
    exact ⟨ho, ha⟩

/-- A run cannot stop where another run of the same program, from the same state and with
the same interactions so far, goes on. -/
theorem Exec.lt_length_of_take_eq {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂) {j : ℕ}
    (hj₁ : j < τ₁.length) (ht : τ₁.take j = τ₂.take j) : j < τ₂.length := by
  by_contra hj₂
  have he : τ₂ = τ₁.take j ++ [] := by
    rw [ht, List.append_nil, List.take_of_length_le (by omega)]
  have hc := h₁.coherent h₂ (τ₁.take j) (τ₁.drop j) [] (List.take_append_drop j τ₁).symm he
  rw [List.drop_eq_getElem_cons hj₁] at hc
  rcases hc with ⟨h0, -⟩ | ⟨_, _, _, _, -, h0, -⟩ <;> cases h0

/-- **Replay determinism** ("same coins and same answers, so the same run"): if two runs of
the same program from the same state received the same answers to their first `j` queries,
their first `j` interactions coincide and their `j`-th questions are equal. This is what
makes rewinding by re-running sound. From `Exec.coherent`. -/
theorem Exec.agree_of_answers {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂) :
    ∀ j (hj₁ : j < τ₁.length) (hj₂ : j < τ₂.length),
      (∀ i (hi₁ : i < τ₁.length) (hi₂ : i < τ₂.length), i < j → τ₁[i].ans = τ₂[i].ans) →
      τ₁.take j = τ₂.take j ∧ τ₁[j].o = τ₂[j].o ∧ τ₁[j].arg = τ₂[j].arg := by
  have hext : ∀ q₁ q₂ : Query ι w, q₁.o = q₂.o → q₁.arg = q₂.arg → q₁.ans = q₂.ans →
      q₁ = q₂ := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h1 h2 h3; cases h1; cases h2; cases h3; rfl
  intro j
  induction j with
  | zero => intro hj₁ hj₂ _; exact ⟨by simp, h₁.next_query_eq h₂ hj₁ hj₂ (by simp)⟩
  | succ j ih =>
    intro hj₁ hj₂ hans
    have hj₁' : j < τ₁.length := by omega
    have hj₂' : j < τ₂.length := by omega
    obtain ⟨ht, ho, ha⟩ := ih hj₁' hj₂' fun i hi₁ hi₂ hi => hans i hi₁ hi₂ (by omega)
    have hq : τ₁[j] = τ₂[j] := hext _ _ ho ha (hans j hj₁' hj₂' (by omega))
    have ht' : τ₁.take (j + 1) = τ₂.take (j + 1) := by
      rw [List.take_succ_eq_append_getElem hj₁', List.take_succ_eq_append_getElem hj₂', ht, hq]
    exact ⟨ht', h₁.next_query_eq h₂ hj₁ hj₂ ht'⟩

end replay

/-! ## The distributional half of an implementation -/

/-- The expectation of `φ` over one well-shaped answer of `J` (the shape of `wpT_query`):
`J`'s aborts and ill-shaped answers contribute nothing. -/
noncomputable def Impl.callExp (SJ : OSpec κ) (J : Impl κ ρ w) (k : κ) (x : List (Word w))
    (ρ₀ : ρ) (φ : List (Word w) → ρ → ℝ≥0∞) : ℝ≥0∞ :=
  (J k x ρ₀).expect fun o => o.elim 0 fun p => ind (p.1.length = SJ.cod k) * φ p.1 p.2

theorem Impl.callExp_eq_tsum (SJ : OSpec κ) (J : Impl κ ρ w) (k : κ) (x : List (Word w))
    (ρ₀ : ρ) (φ : List (Word w) → ρ → ℝ≥0∞) :
    J.callExp SJ k x ρ₀ φ =
      ∑' a, ∑' ρ', J k x ρ₀ (some (a, ρ')) * (ind (a.length = SJ.cod k) * φ a ρ') := by
  unfold Impl.callExp PMF.expect
  rw [← (Option.some_injective (List (Word w) × ρ)).tsum_eq, tsum_prod']
  · rfl
  · intro o ho
    cases o with
    | none => simp at ho
    | some p => exact ⟨p, rfl⟩

@[simp] theorem Impl.callExp_none {SJ : OSpec κ} {J : Impl κ ρ w} {k : κ} {x : List (Word w)}
    {ρ₀ : ρ} (hJ : J k x ρ₀ = PMF.pure none) (φ : List (Word w) → ρ → ℝ≥0∞) :
    J.callExp SJ k x ρ₀ φ = 0 := by
  rw [Impl.callExp, hJ, PMF.expect_pure]; rfl

/-- One deterministic, well-shaped answer. -/
theorem Impl.callExp_some {SJ : OSpec κ} {J : Impl κ ρ w} {k : κ} {x : List (Word w)}
    {ρ₀ ρ' : ρ} {a : List (Word w)} (hJ : J k x ρ₀ = PMF.pure (some (a, ρ')))
    (ha : a.length = SJ.cod k) (φ : List (Word w) → ρ → ℝ≥0∞) :
    J.callExp SJ k x ρ₀ φ = φ a ρ' := by
  rw [Impl.callExp, hJ, PMF.expect_pure]
  simp [ha]

/-- An answer drawn from a distribution `p` and pushed forward. -/
theorem Impl.callExp_map {α : Type} {SJ : OSpec κ} {J : Impl κ ρ w} {k : κ}
    {x : List (Word w)} {ρ₀ : ρ} {p : PMF α} {A : α → List (Word w)} {G : α → ρ}
    (hJ : J k x ρ₀ = p.map fun v => some (A v, G v)) (φ : List (Word w) → ρ → ℝ≥0∞) :
    J.callExp SJ k x ρ₀ φ = p.expect fun v => ind ((A v).length = SJ.cod k) * φ (A v) (G v) := by
  rw [Impl.callExp, hJ, PMF.expect_map]; rfl

/-- Only well-shaped answers matter to a one-call expectation. -/
theorem Impl.callExp_congr {SJ : OSpec κ} {J : Impl κ ρ w} {k : κ} {x : List (Word w)}
    {ρ₀ : ρ} {φ ψ : List (Word w) → ρ → ℝ≥0∞}
    (h : ∀ a ρ', a.length = SJ.cod k → φ a ρ' = ψ a ρ') :
    J.callExp SJ k x ρ₀ φ = J.callExp SJ k x ρ₀ ψ := by
  unfold Impl.callExp
  congr 1; funext o
  cases o with
  | none => rfl
  | some p =>
    by_cases hl : p.1.length = SJ.cod k
    · simp only [Option.elim, h _ _ hl]
    · simp only [Option.elim, ind_false hl, zero_mul]

/-- A left call of a sum world is a call of the left implementation, the right state
untouched. -/
theorem Impl.callExp_sum_inl (S : OSpec ι) (SJ : OSpec κ) (I : Impl ι σ w) (J : Impl κ ρ w)
    (o : ι) (x : List (Word w)) (st : σ × ρ) (φ : List (Word w) → σ × ρ → ℝ≥0∞) :
    (I.sum J).callExp (S.sum SJ) (.inl o) x st φ =
      I.callExp S o x st.1 (fun a σ' => φ a (σ', st.2)) := by
  simp only [Impl.callExp, Impl.sum, PMF.expect_map]
  congr 1; funext o'
  cases o' <;> rfl

/-- A right call of a sum world is a call of the right implementation, the left state
untouched. -/
theorem Impl.callExp_sum_inr (S : OSpec ι) (SJ : OSpec κ) (I : Impl ι σ w) (J : Impl κ ρ w)
    (k : κ) (x : List (Word w)) (st : σ × ρ) (φ : List (Word w) → σ × ρ → ℝ≥0∞) :
    (I.sum J).callExp (S.sum SJ) (.inr k) x st φ =
      J.callExp SJ k x st.2 (fun a ρ' => φ a (st.1, ρ')) := by
  simp only [Impl.callExp, Impl.sum, PMF.expect_map]
  congr 1; funext o'
  cases o' <;> rfl

/-- **The query law as one oracle step**: at a well-shaped call site, a call's expectation
is the implementation's one-call expectation (`Impl.callExp`) of the observable at the
state the answer leaves. -/
theorem wpT_query_callExp {S : OSpec ι} {C : CostModel} (I : Impl ι σ w) {o : ι}
    {dsts args : List Reg} (s : State w) (σ₀ : σ)
    (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
    (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.query o dsts args) s σ₀ f =
      I.callExp S o (args.map s.regs) σ₀
        (fun a σ' => f [⟨o, args.map s.regs, a⟩] (s.setRegs dsts a, 1, 0, 0) σ') := by
  classical
  rw [wpT_query, Impl.callExp_eq_tsum]
  congr 1; funext a; congr 1; funext σ'
  by_cases hl : a.length = S.cod o
  · simp [ha, hd, hn, hl, ind]
  · simp [hl, ind]

/-- **`h` implements the oracle `(SJ, J)` in the world `(S, I)`**, through the abstraction
`α`, which reads the handler-private machine state and the hidden state of `I` and returns
the hidden state of `J`.

* the sure half (`HandlerSafe`): footprint, invariant, per-call time `≤ K`, memory-neutral
  with peak `≤ Mh`;
* `α_local`: `α` reads only the private part of the machine;
* `dist`, **the per-call equation**: at every call site, from every invariant state, the
  law of (the words the expansion leaves in `dsts`, the abstraction afterwards) is one step
  of `J` from the abstraction before. Both sides are sub-distributions, so the expansion's
  faults and divergence are exactly `J`'s aborts.

The equation is a `wp` of handler code in the world `I`, so handlers may draw fresh coins
or call any outer port, and it is proved with the ordinary program logic on the handler. -/
structure Implements (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (SJ : OSpec κ)
    (J : Impl κ ρ w) (h : Handler ι κ w) (F : Footprint) (α : State w → σ → ρ)
    (Inv : State w → Prop) (K Mh : ℕ) : Prop extends HandlerSafe S C SJ h F Inv K Mh where
  /-- The abstraction reads only the private part of the machine (and `I`'s state). -/
  α_local : ∀ σ₀ s s', F.AgreeOn s s' → α s σ₀ = α s' σ₀
  /-- The per-call equation. -/
  dist : ∀ k dsts args, CallSite F SJ k dsts args → ∀ s σ₀, Inv s →
    ∀ φ : List (Word w) → ρ → ℝ≥0∞,
      wp S I C (h k dsts args) s σ₀ (fun r σ' => φ (dsts.map r.1.regs) (α r.1 σ')) =
        J.callExp SJ k (args.map s.regs) (α s σ₀) φ

/-- **Calls implement themselves**, with the identity abstraction, any footprint, cost 1
and no memory. -/
theorem Implements.pass (S : OSpec ι) (I : Impl ι σ w) (C : CostModel) (F : Footprint) :
    Implements S I C S I Handler.pass F (fun _ σ₀ => σ₀) (fun _ => True) 1 0 where
  inv_local _ _ _ _ := trivial
  writes _ _ _ _ _ _ hw := hw
  touches _ _ _ _ _ ht := ht.elim
  safe k dsts args _ s τ s' t d p _ he := by
    obtain ⟨-, -, -, ans, -, -, -, rfl, rfl, rfl⟩ := Exec.query_iff.mp he
    exact ⟨trivial, le_rfl, rfl, le_rfl⟩
  α_local _ _ _ _ := rfl
  dist k dsts args cs s σ₀ _ φ := by
    obtain ⟨ha, hd, hn, -, -⟩ := cs
    classical
    rw [Handler.pass, wp_query I s σ₀ ha hd hn, Impl.callExp_eq_tsum]
    congr 1; funext a; congr 1; funext σ'
    by_cases hl : a.length = S.cod k
    · rw [ind_true hl, one_mul, map_regs_setRegs _ hn (hd.trans hl.symm)]; simp [hl]
    · rw [ind_false hl, zero_mul]; simp [hl]

/-- **Pass the outer calls through.** A handler implementing `(SJ, J)` in a world with a
stateless outer implementation (hidden state `Unit`, e.g. the uniform tape), with an
abstraction `β` of its private state, extends to the sum handler
`Handler.sum Handler.pass h`, which implements the sum world `(S.sum SJ, I.sum J)`: outer
calls stay calls (cost `1 ≤ K`, they write only their destinations, so `β` and `Inv` are
unchanged), `κ` calls are expanded by `h`. This is the hypothesis `ProbTriple.link` takes.

The outer world must be stateless because a right call of `I.sum J` leaves the left state
alone, while the expansion of `h` may call the outer ports. -/
theorem Implements.sum_pass {S : OSpec ι} {I : Impl ι Unit w} {C : CostModel}
    {SJ : OSpec κ} {J : Impl κ ρ w} {h : Handler ι κ w} {F : Footprint} {β : State w → ρ}
    {Inv : State w → Prop} {K Mh : ℕ}
    (hI : Implements S I C SJ J h F (fun s _ => β s) Inv K Mh) (hK : 1 ≤ K) :
    Implements S I C (S.sum SJ) (I.sum J) (Handler.sum Handler.pass h) F
      (fun s σ₀ => (σ₀, β s)) Inv K Mh where
  inv_local := hI.inv_local
  writes k dsts args cs r hr hw := by
    cases k with
    | inl o => exact hw
    | inr k => exact hI.writes k dsts args cs r hr hw
  touches k dsts args cs b ht := by
    cases k with
    | inl o => exact ht.elim
    | inr k => exact hI.touches k dsts args cs b ht
  safe k dsts args cs s τ s' t d p hs he := by
    cases k with
    | inl o =>
      obtain ⟨-, -, -, ans, -, -, rfl, rfl, rfl, rfl⟩ := Exec.query_iff.mp he
      exact ⟨hI.inv_local _ _ (Footprint.agreeOn_setRegs cs.2.2.2.1 ans) hs, hK, rfl,
        Nat.cast_nonneg _⟩
    | inr k => exact hI.safe k dsts args cs s τ s' t d p hs he
  α_local σ₀ s s' h := by simp only [hI.α_local () s s' h]
  dist k dsts args cs s σ₀ hs φ := by
    cases k with
    | inl o =>
      obtain ⟨ha, hd, hn, hdst, -⟩ := cs
      rw [Impl.callExp_sum_inl]
      simp only [Handler.sum, Handler.pass, wp]
      rw [wpT_query_callExp I s σ₀ ha hd hn]
      refine Impl.callExp_congr fun a σ' hl => ?_
      rw [map_regs_setRegs _ hn (hd.trans hl.symm),
        hI.α_local () _ _ (Footprint.agreeOn_setRegs hdst a).symm]
    | inr k =>
      rw [Impl.callExp_sum_inr]
      exact hI.dist k dsts args cs s () hs (fun a ρ' => φ a ((), ρ'))

/-! ## Two-sided coupling of expectation functionals -/

/-- `E₁` and `E₂` are **coupled along `R`**: an observable dominated along `R` has a
dominated expectation, in both directions. -/
def Coupled {X Y : Type} (R : X → Y → Prop) (E₁ : (X → ℝ≥0∞) → ℝ≥0∞)
    (E₂ : (Y → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  (∀ f g, (∀ x y, R x y → f x ≤ g y) → E₁ f ≤ E₂ g) ∧
    (∀ f g, (∀ x y, R x y → g y ≤ f x) → E₂ g ≤ E₁ f)

namespace Coupled

variable {X Y X' Y' : Type} {R : X → Y → Prop} {R' : X' → Y' → Prop}
  {E₁ : (X → ℝ≥0∞) → ℝ≥0∞} {E₂ : (Y → ℝ≥0∞) → ℝ≥0∞}

/-- Observables equal along `R` have equal expectations. -/
theorem eq (h : Coupled R E₁ E₂) {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}
    (hfg : ∀ x y, R x y → f x = g y) : E₁ f = E₂ g :=
  le_antisymm (h.1 f g fun x y hr => (hfg x y hr).le) (h.2 f g fun x y hr => (hfg x y hr).ge)

theorem mono (h : Coupled R E₁ E₂) {R₂ : X → Y → Prop} (hR : ∀ x y, R x y → R₂ x y) :
    Coupled R₂ E₁ E₂ :=
  ⟨fun f g hfg => h.1 f g fun x y hr => hfg x y (hR x y hr),
    fun f g hfg => h.2 f g fun x y hr => hfg x y (hR x y hr)⟩

theorem zero : Coupled R (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

/-- Two point evaluations at related points. -/
theorem point {x : X} {y : Y} (hr : R x y) : Coupled R (fun f => f x) (fun g => g y) :=
  ⟨fun _ _ hfg => hfg x y hr, fun _ _ hfg => hfg x y hr⟩

theorem map (h : Coupled R E₁ E₂) {m₁ : X → X'} {m₂ : Y → Y'}
    (hm : ∀ x y, R x y → R' (m₁ x) (m₂ y)) :
    Coupled R' (fun f => E₁ fun x => f (m₁ x)) (fun g => E₂ fun y => g (m₂ y)) :=
  ⟨fun _ _ hfg => h.1 _ _ fun x y hr => hfg _ _ (hm x y hr),
    fun _ _ hfg => h.2 _ _ fun x y hr => hfg _ _ (hm x y hr)⟩

theorem bind (h : Coupled R E₁ E₂) {K₁ : X → (X' → ℝ≥0∞) → ℝ≥0∞}
    {K₂ : Y → (Y' → ℝ≥0∞) → ℝ≥0∞} (hK : ∀ x y, R x y → Coupled R' (K₁ x) (K₂ y)) :
    Coupled R' (fun f => E₁ fun x => K₁ x f) (fun g => E₂ fun y => K₂ y g) :=
  ⟨fun f g hfg => h.1 _ _ fun x y hr => (hK x y hr).1 f g hfg,
    fun f g hfg => h.2 _ _ fun x y hr => (hK x y hr).2 f g hfg⟩

theorem iSup {E₁ : ℕ → (X → ℝ≥0∞) → ℝ≥0∞} {E₂ : ℕ → (Y → ℝ≥0∞) → ℝ≥0∞}
    (h : ∀ n, Coupled R (E₁ n) (E₂ n)) :
    Coupled R (fun f => ⨆ n, E₁ n f) (fun g => ⨆ n, E₂ n g) :=
  ⟨fun f g hfg => iSup_mono fun n => (h n).1 f g hfg,
    fun f g hfg => iSup_mono fun n => (h n).2 f g hfg⟩

end Coupled

/-! ## The hard lemma -/

/-- A concrete outcome (with `I`'s state) and an abstract run (transcript, outcome, `J`'s
state) are related: the abstract state is the abstraction, the states agree off the
footprint, the invariant holds, time is within `K - 1` per abstract call, net memory is
equal, and the peak is within `Mh`. -/
def LinkRel (F : Footprint) (α : State w → σ → ρ) (Inv : State w → Prop) (K Mh : ℕ)
    (x : Outcome w × σ) (y : Transcript κ w × Outcome w × ρ) : Prop :=
  y.2.2 = α x.1.1 x.2 ∧ F.AgreeOff y.2.1.1 x.1.1 ∧ Inv x.1.1 ∧
    x.1.2.1 ≤ y.2.1.2.1 + (K - 1) * y.1.length ∧ x.1.2.2.1 = y.2.1.2.2.1 ∧
    x.1.2.2.2 ≤ y.2.1.2.2.2 + Mh

section coupled

variable {S : OSpec ι} {I : Impl ι σ w} {C : CostModel} {SJ : OSpec κ} {J : Impl κ ρ w}
  {h : Handler ι κ w} {F : Footprint} {α : State w → σ → ρ} {Inv : State w → Prop} {K Mh : ℕ}

variable (S I C SJ J h F α Inv K Mh) in
/-- The statement of the hard lemma for one statement, over all related starts. -/
def LinkGood (c : Stmt κ w) : Prop :=
  ∀ s sa σ₀, F.AgreeOff sa s → Inv s →
    Coupled (LinkRel F α Inv K Mh)
      (fun f => wpT S I C (c.subst h) s σ₀ fun _ r σ' => f (r, σ'))
      (fun g => wpT SJ J C c sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ'))

/-- Port-free leaves: both sides are point evaluations at related outcomes, or both zero. -/
theorem linkGood_leaf (hinv : ∀ s s', F.AgreeOn s s' → Inv s → Inv s')
    (hα : ∀ σ₀ s s', F.AgreeOn s s' → α s σ₀ = α s' σ₀) {c : Stmt Empty w}
    (hc : c.Avoids F) : LinkGood S I C SJ J h F α Inv K Mh (c.mapO Empty.elim) := by
  intro s sa σ₀ hsa hs
  rw [Stmt.subst_mapO, Stmt.subst_empty]
  by_cases hex : ∃ r : Outcome w, Exec S C (c.mapO Empty.elim) s [] r.1 r.2.1 r.2.2.1 r.2.2.2
  · obtain ⟨r, he⟩ := hex
    obtain ⟨-, sa', ea, hag, hon⟩ := Exec.transfer_empty (SJ := SJ) hc he hsa
    have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
        wpT S I C (c.mapO Empty.elim) s σ₀ fun _ r σ' => f (r, σ')) = fun f => f (r, σ₀) :=
      funext fun f => wpT_of_exec_nil he _
    have e₂ : (fun g : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
        wpT SJ J C (c.mapO Empty.elim) sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ')) =
        fun g => g ([], (sa', r.2.1, r.2.2.1, r.2.2.2), α s σ₀) :=
      funext fun g => wpT_of_exec_nil (r := (sa', r.2.1, r.2.2.1, r.2.2.2)) ea _
    rw [e₁, e₂]
    exact Coupled.point ⟨hα σ₀ _ _ hon, hag, hinv _ _ hon hs, by simp, rfl, by simp⟩
  · have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
        wpT S I C (c.mapO Empty.elim) s σ₀ fun _ r σ' => f (r, σ')) = fun _ => 0 := by
      funext f
      refine wpT_eq_zero_of_not_exec (fun τ s' t d p he => hex ?_) _
      obtain ⟨rfl, -⟩ := Exec.transfer_empty (SJ := SJ) hc he (Footprint.AgreeOff.refl s)
      exact ⟨(s', t, d, p), he⟩
    have e₂ : (fun g : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
        wpT SJ J C (c.mapO Empty.elim) sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ')) =
        fun _ => 0 := by
      funext g
      refine wpT_eq_zero_of_not_exec (fun τ s' t d p he => hex ?_) _
      obtain ⟨-, s'', e, -⟩ := Exec.transfer_empty (SJ := S) hc he hsa.symm
      exact ⟨(s'', t, d, p), e⟩
    rw [e₁, e₂]
    exact Coupled.zero

theorem linkGood_stuck : LinkGood S I C SJ J h F α Inv K Mh Stmt.stuck := by
  intro s sa σ₀ _ _
  have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
      wpT S I C ((Stmt.stuck : Stmt κ w).subst h) s σ₀ fun _ r σ' => f (r, σ')) =
      fun _ => 0 :=
    funext fun _ => wpT_eq_zero_of_not_exec (fun _ _ _ _ _ => Exec.not_stuck) _
  have e₂ : (fun g : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
      wpT SJ J C Stmt.stuck sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ')) = fun _ => 0 :=
    funext fun _ => wpT_eq_zero_of_not_exec (fun _ _ _ _ _ => Exec.not_stuck) _
  rw [e₁, e₂]
  exact Coupled.zero

theorem linkGood_seq {a b : Stmt κ w} (ha : LinkGood S I C SJ J h F α Inv K Mh a)
    (hb : LinkGood S I C SJ J h F α Inv K Mh b) : LinkGood S I C SJ J h F α Inv K Mh (a ;; b) := by
  intro s sa σ₀ hsa hs
  have hbind := Coupled.bind (ha s sa σ₀ hsa hs)
    (K₁ := fun x f => wpT S I C (b.subst h) x.1.1 x.2 fun _ r₂ σ₂ => f (seqOut x.1 r₂, σ₂))
    (K₂ := fun y g => wpT SJ J C b y.2.1.1 y.2.2 fun τ₂ r₂ ρ₂ => g (y.1 ++ τ₂, seqOut y.2.1 r₂, ρ₂))
    (R' := LinkRel F α Inv K Mh) (fun x y hr => by
      obtain ⟨hρ, hag, hI, ht, hd, hp⟩ := hr
      have hk := (hb x.1.1 y.2.1.1 x.2 hag hI).map
        (m₁ := fun x' : Outcome w × σ => (seqOut x.1 x'.1, x'.2))
        (m₂ := fun y' : Transcript κ w × Outcome w × ρ => (y.1 ++ y'.1, seqOut y.2.1 y'.2.1, y'.2.2))
        (R' := LinkRel F α Inv K Mh) (fun x' y' hr' => by
          obtain ⟨hρ', hag', hI', ht', hd', hp'⟩ := hr'
          refine ⟨hρ', hag', hI', ?_, ?_, ?_⟩ <;> simp only [seqOut, List.length_append,
            Nat.mul_add] at * <;> omega)
      rw [hρ]
      exact hk)
  have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
      wpT S I C ((a ;; b).subst h) s σ₀ fun _ r σ' => f (r, σ')) =
      fun f => wpT S I C (a.subst h) s σ₀ fun _ r σ' =>
        wpT S I C (b.subst h) r.1 σ' fun _ r₂ σ₂ => f (seqOut r r₂, σ₂) :=
    funext fun f => by rw [Stmt.subst_seq, wpT_seq]
  have e₂ : (fun g : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
      wpT SJ J C (a ;; b) sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ')) =
      fun g => wpT SJ J C a sa (α s σ₀) fun τ r ρ' =>
        wpT SJ J C b r.1 ρ' fun τ₂ r₂ ρ₂ => g (τ ++ τ₂, seqOut r r₂, ρ₂) :=
    funext fun g => by rw [wpT_seq]
  rw [e₁, e₂]
  exact hbind

theorem linkGood_ifNZ {r : Reg} {a b : Stmt κ w} (hr : ¬ F.reg r)
    (ha : LinkGood S I C SJ J h F α Inv K Mh a) (hb : LinkGood S I C SJ J h F α Inv K Mh b) :
    LinkGood S I C SJ J h F α Inv K Mh (.ifNZ r a b) := by
  intro s sa σ₀ hsa hs
  have hrr : sa.regs r = s.regs r := hsa.1 r hr
  have hm : ∀ x y, LinkRel (κ := κ) F α Inv K Mh x y →
      LinkRel (κ := κ) F α Inv K Mh ((x.1.1, C.branch + x.1.2.1, x.1.2.2), x.2)
        (y.1, (y.2.1.1, C.branch + y.2.1.2.1, y.2.1.2.2), y.2.2) := by
    rintro x y ⟨hρ, hag, hI, ht, hd, hp⟩
    exact ⟨hρ, hag, hI, by simp only at *; omega, hd, hp⟩
  by_cases hz : s.regs r = 0
  · have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
        wpT S I C ((Stmt.ifNZ r a b).subst h) s σ₀ fun _ r σ' => f (r, σ')) =
        fun f => wpT S I C (b.subst h) s σ₀ fun _ r σ' =>
          f ((r.1, C.branch + r.2.1, r.2.2), σ') :=
      funext fun f => by rw [Stmt.subst_ifNZ, wpT_ifNZ_false hz]
    have e₂ : (fun g : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
        wpT SJ J C (.ifNZ r a b) sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ')) =
        fun g => wpT SJ J C b sa (α s σ₀) fun τ r ρ' =>
          g (τ, (r.1, C.branch + r.2.1, r.2.2), ρ') :=
      funext fun g => by rw [wpT_ifNZ_false (hrr.trans hz)]
    rw [e₁, e₂]
    exact (hb s sa σ₀ hsa hs).map (m₁ := fun x => ((x.1.1, C.branch + x.1.2.1, x.1.2.2), x.2))
      (m₂ := fun y => (y.1, (y.2.1.1, C.branch + y.2.1.2.1, y.2.1.2.2), y.2.2)) hm
  · have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
        wpT S I C ((Stmt.ifNZ r a b).subst h) s σ₀ fun _ r σ' => f (r, σ')) =
        fun f => wpT S I C (a.subst h) s σ₀ fun _ r σ' =>
          f ((r.1, C.branch + r.2.1, r.2.2), σ') :=
      funext fun f => by rw [Stmt.subst_ifNZ, wpT_ifNZ_true hz]
    have e₂ : (fun g : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
        wpT SJ J C (.ifNZ r a b) sa (α s σ₀) fun τ r ρ' => g (τ, r, ρ')) =
        fun g => wpT SJ J C a sa (α s σ₀) fun τ r ρ' =>
          g (τ, (r.1, C.branch + r.2.1, r.2.2), ρ') :=
      funext fun g => by rw [wpT_ifNZ_true (by rw [hrr]; exact hz)]
    rw [e₁, e₂]
    exact (ha s sa σ₀ hsa hs).map (m₁ := fun x => ((x.1.1, C.branch + x.1.2.1, x.1.2.2), x.2))
      (m₂ := fun y => (y.1, (y.2.1.1, C.branch + y.2.1.2.1, y.2.1.2.2), y.2.2)) hm

theorem linkGood_while {g b : Stmt κ w} {r : Reg} (hr : ¬ F.reg r)
    (hinv : ∀ s s', F.AgreeOn s s' → Inv s → Inv s')
    (hα : ∀ σ₀ s s', F.AgreeOn s s' → α s σ₀ = α s' σ₀)
    (hg : LinkGood S I C SJ J h F α Inv K Mh g) (hb : LinkGood S I C SJ J h F α Inv K Mh b) :
    LinkGood S I C SJ J h F α Inv K Mh (.whileNZ g r b) := by
  have hu : ∀ n, LinkGood S I C SJ J h F α Inv K Mh (Stmt.unroll g r b n) := by
    intro n
    induction n with
    | zero => exact linkGood_stuck
    | succ n ih =>
      exact linkGood_seq hg (linkGood_ifNZ hr (linkGood_seq hb ih)
        (linkGood_leaf (c := .skip) hinv hα trivial))
  intro s sa σ₀ hsa hs
  have e₁ : (fun f : Outcome w × σ → ℝ≥0∞ =>
      wpT S I C ((Stmt.whileNZ g r b).subst h) s σ₀ fun _ r σ' => f (r, σ')) =
      fun f => ⨆ n, wpT S I C ((Stmt.unroll g r b n).subst h) s σ₀ fun _ r σ' => f (r, σ') :=
    funext fun f => by
      rw [Stmt.subst_whileNZ, wpT_whileNZ_eq_iSup_unroll]
      simp only [Stmt.subst_unroll]
  have e₂ : (fun g' : Transcript κ w × Outcome w × ρ → ℝ≥0∞ =>
      wpT SJ J C (.whileNZ g r b) sa (α s σ₀) fun τ r ρ' => g' (τ, r, ρ')) =
      fun g' => ⨆ n, wpT SJ J C (Stmt.unroll g r b n) sa (α s σ₀) fun τ r ρ' => g' (τ, r, ρ') :=
    funext fun g' => by rw [wpT_whileNZ_eq_iSup_unroll]
  rw [e₁, e₂]
  exact Coupled.iSup fun n => hu n s sa σ₀ hsa hs

/-- **The call case**, the only place `Implements` is used: the abstract call's expectation
is the handler's expectation of the abstract call's observable at the answer it left in the
destinations. -/
theorem Implements.wpT_query_eq (hI : Implements S I C SJ J h F α Inv K Mh) {k : κ}
    {dsts args : List Reg} (cs : CallSite F SJ k dsts args) {s sa : State w}
    (hsa : F.AgreeOff sa s) (hs : Inv s) (σ₀ : σ)
    (g : Transcript κ w × Outcome w × ρ → ℝ≥0∞) :
    wpT SJ J C (.query k dsts args) sa (α s σ₀) (fun τ r ρ' => g (τ, r, ρ')) =
      wpT S I C (h k dsts args) s σ₀ fun _ r σ' =>
        g ([⟨k, args.map sa.regs, dsts.map r.1.regs⟩],
          (sa.setRegs dsts (dsts.map r.1.regs), 1, 0, 0), α r.1 σ') := by
  classical
  obtain ⟨ha, hd, hn, hdst, hargs⟩ := cs
  have hargs' : args.map sa.regs = args.map s.regs :=
    List.map_congr_left fun r hr => hsa.1 r (hargs r hr)
  have := hI.dist k dsts args ⟨ha, hd, hn, hdst, hargs⟩ s σ₀ hs
    (fun a ρ' => g ([⟨k, args.map sa.regs, a⟩], (sa.setRegs dsts a, 1, 0, 0), ρ'))
  simp only [wp] at this
  rw [this, wpT_query, Impl.callExp_eq_tsum, hargs']
  congr 1; funext a; congr 1; funext ρ'
  by_cases hl : a.length = SJ.cod k
  · rw [ind_true hl, one_mul]; simp [ha, hd, hn, hl]
  · rw [ind_false hl, zero_mul]; simp [hl]

theorem linkGood_query (hI : Implements S I C SJ J h F α Inv K Mh) {k : κ}
    {dsts args : List Reg} (cs : CallSite F SJ k dsts args) :
    LinkGood S I C SJ J h F α Inv K Mh (.query k dsts args) := by
  intro s sa σ₀ hsa hs
  have hrel : ∀ τ r σ', Exec S C (h k dsts args) s τ r.1 r.2.1 r.2.2.1 r.2.2.2 →
      LinkRel F α Inv K Mh (r, σ') ([⟨k, args.map sa.regs, dsts.map r.1.regs⟩],
        (sa.setRegs dsts (dsts.map r.1.regs), 1, 0, 0), α r.1 σ') := by
    intro τ r σ' he
    obtain ⟨hI', ht, hd0, hp⟩ := hI.safe k dsts args cs s τ _ _ _ _ hs he
    exact ⟨rfl, hI.agreeOff_call cs hsa he, hI', by simp; omega, hd0, by simpa using hp⟩
  refine ⟨fun f g hfg => ?_, fun f g hfg => ?_⟩
  · simp only [Stmt.subst_query]
    rw [hI.wpT_query_eq cs hsa hs σ₀ g]
    exact wpT_mono_support fun τ r σ' he _ => hfg _ _ (hrel τ r σ' he)
  · simp only [Stmt.subst_query]
    rw [hI.wpT_query_eq cs hsa hs σ₀ g]
    exact wpT_mono_support fun τ r σ' he _ => hfg _ _ (hrel τ r σ' he)

/-- **The hard lemma.** From related starts (agreeing off the footprint, the invariant at
the concrete one), the linked code against `I` and the original code against `J` are
coupled along `LinkRel`. One induction on the statement proves both halves. -/
theorem Implements.coupled (hI : Implements S I C SJ J h F α Inv K Mh) {c : Stmt κ w}
    (hc : c.Avoids F) (hw : c.WellArity SJ) {s sa : State w} (hsa : F.AgreeOff sa s)
    (hs : Inv s) (σ₀ : σ) :
    Coupled (LinkRel F α Inv K Mh)
      (fun f => wp S I C (c.subst h) s σ₀ (fun r σ' => f (r, σ')))
      (fun g => wpT SJ J C c sa (α s σ₀) (fun τ r ρ' => g (τ, r, ρ'))) := by
  have hinv := hI.inv_local
  have hα := hI.α_local
  suffices H : LinkGood S I C SJ J h F α Inv K Mh c from H s sa σ₀ hsa hs
  induction c with
  | skip => exact linkGood_leaf (c := .skip) hinv hα hc
  | imm r v => exact linkGood_leaf (c := .imm r v) hinv hα hc
  | mov r a => exact linkGood_leaf (c := .mov r a) hinv hα hc
  | un op r a => exact linkGood_leaf (c := .un op r a) hinv hα hc
  | bin op r a b => exact linkGood_leaf (c := .bin op r a b) hinv hα hc
  | memAlloc b n => exact linkGood_leaf (c := .memAlloc b n) hinv hα hc
  | memAllocI b n => exact linkGood_leaf (c := .memAllocI b n) hinv hα hc
  | memFree b => exact linkGood_leaf (c := .memFree b) hinv hα hc
  | memLen r b => exact linkGood_leaf (c := .memLen r b) hinv hα hc
  | memLoad r b i => exact linkGood_leaf (c := .memLoad r b i) hinv hα hc
  | memStore b i src => exact linkGood_leaf (c := .memStore b i src) hinv hα hc
  | memPush b src => exact linkGood_leaf (c := .memPush b src) hinv hα hc
  | memPop b => exact linkGood_leaf (c := .memPop b) hinv hα hc
  | query k dsts args => exact linkGood_query hI ⟨hw.1, hw.2.1, hw.2.2, hc.1, hc.2⟩
  | seq a b iha ihb => exact linkGood_seq (iha hc.1 hw.1) (ihb hc.2 hw.2)
  | ifNZ r a b iha ihb => exact linkGood_ifNZ hc.1 (iha hc.2.1 hw.1) (ihb hc.2.2 hw.2)
  | whileNZ g r b ihg ihb =>
    exact linkGood_while hc.2.1 hinv hα (ihg hc.1 hw.1) (ihb hc.2.2 hw.2)

end coupled

/-! ## The linking theorems -/

section linking

variable {S : OSpec ι} {I : Impl ι σ w} {C : CostModel} {SJ : OSpec κ} {J : Impl κ ρ w}
  {h : Handler ι κ w} {F : Footprint} {α : State w → σ → ρ} {Inv : State w → Prop} {K Mh : ℕ}

/-- **The linking theorem, with an expected call count.** A specification of `c` against the
oracle `J`, and handler code implementing `J` in the world `(S, I)`, give a specification of
the linked code `c.subst h` against `I`:

* pre- and postconditions read the abstract oracle state through `α`; the postcondition must
  not read the handler-private machine state (`hQ`);
* the handler invariant `Inv` is assumed and re-established;
* expected time `T + (K - 1) · N`, where `N` bounds the expected number of calls;
* net memory `D` unchanged (handlers are memory-neutral), peak `M + Mh`: the handlers'
  scratch is charged, and their persistent buffers are charged where the surrounding code
  reserves them. -/
theorem ProbTriple.subst' (hI : Implements S I C SJ J h F α Inv K Mh) {c : Stmt κ w}
    (hc : c.Avoids F) (hw : c.WellArity SJ) {P Q : State w → ρ → Prop}
    (hQ : ∀ s s' ρ₀, F.AgreeOff s s' → Q s ρ₀ → Q s' ρ₀) {T N : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple SJ J C P c Q T D M)
    (hN : ∀ s ρ₀, P s ρ₀ → wpT SJ J C c s ρ₀ (fun τ _ _ => (τ.length : ℝ≥0∞)) ≤ N) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (α s σ₀)) (c.subst h)
      (fun s σ₀ => Inv s ∧ Q s (α s σ₀)) (T + ((K - 1 : ℕ) : ℝ≥0∞) * N) D (M + Mh) := by
  classical
  rintro s σ₀ ⟨hs, hP⟩
  obtain ⟨hmass, htime⟩ := hA s (α s σ₀) hP
  have hcp := hI.coupled hc hw (Footprint.AgreeOff.refl s) hs σ₀
  refine ⟨le_antisymm (wp_le_one fun _ _ => ind_le_one _) ?_, ?_⟩
  · rw [← hmass]
    refine hcp.2 (fun x => ind ((Inv x.1.1 ∧ Q x.1.1 (α x.1.1 x.2)) ∧ x.1.2.2.1 ≤ D ∧
      x.1.2.2.2 ≤ M + Mh)) (fun y => ind (Q y.2.1.1 y.2.2 ∧ y.2.1.2.2.1 ≤ D ∧
      y.2.1.2.2.2 ≤ M)) ?_
    rintro x y ⟨hρ, hag, hIc, -, hd, hp⟩
    exact ind_mono fun ⟨hq, hD, hM⟩ => ⟨⟨hIc, hρ ▸ hQ _ _ _ hag hq⟩, hd ▸ hD, by omega⟩
  · calc wp S I C (c.subst h) s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞))
        ≤ wpT SJ J C c s (α s σ₀)
            (fun τ r _ => (r.2.1 : ℝ≥0∞) + ((K - 1 : ℕ) : ℝ≥0∞) * (τ.length : ℝ≥0∞)) := by
          refine hcp.1 (fun x => (x.1.2.1 : ℝ≥0∞))
            (fun y => (y.2.1.2.1 : ℝ≥0∞) + ((K - 1 : ℕ) : ℝ≥0∞) * (y.1.length : ℝ≥0∞)) ?_
          rintro x y ⟨-, -, -, ht, -, -⟩
          exact_mod_cast ht
      _ = wp SJ J C c s (α s σ₀) (fun r _ => (r.2.1 : ℝ≥0∞)) +
            ((K - 1 : ℕ) : ℝ≥0∞) *
              wpT SJ J C c s (α s σ₀) (fun τ _ _ => (τ.length : ℝ≥0∞)) := by
          rw [wpT_add, wpT_const_mul]
      _ ≤ T + ((K - 1 : ℕ) : ℝ≥0∞) * N := by
          gcongr
          exact hN s _ hP

/-- **The linking theorem.** Every call costs 1 (D1), so the expected number of calls is at
most the expected time (`ProbTriple.expected_length_le`) and each call becomes at most `K`:
expected time `K · T`, net memory `D`, peak `M + Mh`. -/
theorem ProbTriple.subst (hI : Implements S I C SJ J h F α Inv K Mh) (hK : 1 ≤ K)
    {c : Stmt κ w} (hc : c.Avoids F) (hw : c.WellArity SJ) {P Q : State w → ρ → Prop}
    (hQ : ∀ s s' ρ₀, F.AgreeOff s s' → Q s ρ₀ → Q s' ρ₀) {T : ℝ≥0∞} {D M : ℤ}
    (hA : ProbTriple SJ J C P c Q T D M) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (α s σ₀)) (c.subst h)
      (fun s σ₀ => Inv s ∧ Q s (α s σ₀)) (K * T) D (M + Mh) := by
  refine (ProbTriple.subst' hI hc hw hQ hA fun s ρ₀ hP => hA.expected_length_le hP).conseq
    (fun _ _ h => h) (fun _ _ h => h) (le_of_eq ?_) le_rfl le_rfl
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rw [add_comm]

/-- **Linking one half of a sum world.** The code calls `ι ⊕ κ`; its `κ` calls are answered
by `h`, its `ι` calls go through. A specification against `I.sum J` becomes one against `I`
alone, with `J`'s state read off the handler's private state through `β`. Over a stateless
outer world the hypothesis is `Implements.sum_pass` of an implementation of `J` alone
(worked example: `CaliperExamples/Linking.lean`). -/
theorem ProbTriple.link {β : State w → ρ}
    (hI : Implements S I C (S.sum SJ) (I.sum J) (Handler.sum Handler.pass h) F
      (fun s σ₀ => (σ₀, β s)) Inv K Mh) (hK : 1 ≤ K)
    {c : Stmt (ι ⊕ κ) w} (hc : c.Avoids F) (hw : c.WellArity (S.sum SJ))
    {P Q : State w → σ × ρ → Prop} (hQ : ∀ s s' st, F.AgreeOff s s' → Q s st → Q s' st)
    {T : ℝ≥0∞} {D M : ℤ} (hA : ProbTriple (S.sum SJ) (I.sum J) C P c Q T D M) :
    ProbTriple S I C (fun s σ₀ => Inv s ∧ P s (σ₀, β s)) (c.link h)
      (fun s σ₀ => Inv s ∧ Q s (σ₀, β s)) (K * T) D (M + Mh) :=
  ProbTriple.subst hI hK hc hw hQ hA

end linking

/-! ## Bounded logs: `Impl.record` -/

/-- The answers of a transcript, per port, in order. -/
def ansLog [DecidableEq κ] (τ : Transcript κ w) (k : κ) : List (List (Word w)) :=
  (τ.filter fun q => q.o = k).map (·.ans)

@[simp] theorem ansLog_nil [DecidableEq κ] (k : κ) : ansLog ([] : Transcript κ w) k = [] := rfl

theorem ansLog_cons [DecidableEq κ] (q : Query κ w) (τ : Transcript κ w) (k : κ) :
    ansLog (q :: τ) k = if q.o = k then q.ans :: ansLog τ k else ansLog τ k := by
  unfold ansLog
  by_cases h : q.o = k <;> simp [h]

theorem ansLog_append [DecidableEq κ] (τ₁ τ₂ : Transcript κ w) (k : κ) :
    ansLog (τ₁ ++ τ₂) k = ansLog τ₁ k ++ ansLog τ₂ k := by
  simp [ansLog, List.filter_append]

theorem length_ansLog_le [DecidableEq κ] (τ : Transcript κ w) (k : κ) :
    (ansLog τ k).length ≤ τ.length := by
  unfold ansLog
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- **`J` with a per-port answer log of capacity `q`** in its hidden state: a call to `k`
with `q k` answers already logged aborts, every other call is `J`'s, with its answer
appended to `k`'s log. A handler that logs into a buffer of capacity `q k` implements it
exactly (the full buffer faults exactly when the record aborts), and the log records *what*
was answered, which rewinding needs. -/
noncomputable def Impl.record [DecidableEq κ] (J : Impl κ ρ w) (q : κ → ℕ) :
    Impl κ (ρ × (κ → List (List (Word w)))) w := fun k x st =>
  if (st.2 k).length < q k then
    (J k x st.1).map (Option.map fun p =>
      (p.1, (p.2, Function.update st.2 k (st.2 k ++ [p.1]))))
  else PMF.pure none

theorem Impl.record_apply_some [DecidableEq κ] (J : Impl κ ρ w) (q : κ → ℕ) (k : κ)
    (x : List (Word w)) (ρ₀ ρ₁ : ρ) (L L₁ : κ → List (List (Word w))) (a : List (Word w)) :
    J.record q k x (ρ₀, L) (some (a, (ρ₁, L₁))) =
      ind ((L k).length < q k ∧ L₁ = Function.update L k (L k ++ [a])) *
        J k x ρ₀ (some (a, ρ₁)) := by
  classical
  let g : List (Word w) × ρ → List (Word w) × (ρ × (κ → List (List (Word w)))) :=
    fun p => (p.1, (p.2, Function.update L k (L k ++ [p.1])))
  have hg : Function.Injective (Option.map g) :=
    Option.map_injective fun p p' h => by
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1
  unfold Impl.record
  by_cases hlt : (L k).length < q k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    by_cases hL : L₁ = Function.update L k (L k ++ [a])
    · subst hL
      rw [ind_true ⟨hlt, rfl⟩, one_mul]
      exact pmf_map_apply_of_injective _ hg (some (a, ρ₁))
    · rw [ind_false fun h => hL h.2, zero_mul]
      refine pmf_map_apply_of_not_mem_range _ fun o ho => ?_
      cases o with
      | none => cases ho
      | some p =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
        exact hL (by rw [← ho.2.2, ho.1])
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), ind_false fun h => hlt h.1, zero_mul]
    simp

/-- **The record's trace law (exact).** The log is the initial log plus the transcript's
answers, and the weight is `J`'s, cut to the transcripts whose logs fit. The log only grows,
so "every call was allowed" is "the final logs fit". -/
theorem trace_record [DecidableEq κ] (J : Impl κ ρ w) (q : κ → ℕ) {L : κ → List (List (Word w))}
    (hL : ∀ k, (L k).length ≤ q k) (ρ₀ ρ' : ρ) (L' : κ → List (List (Word w)))
    (τ : Transcript κ w) :
    trace (J.record q) (ρ₀, L) τ (ρ', L') =
      trace J ρ₀ τ ρ' * ind (L' = (fun k => L k ++ ansLog τ k) ∧
        ∀ k, (L k ++ ansLog τ k).length ≤ q k) := by
  classical
  induction τ generalizing ρ₀ L with
  | nil =>
    simp only [trace_nil, ansLog_nil, List.append_nil]
    have hLL : (fun k => L k) = L := rfl
    rw [hLL]
    by_cases h1 : ρ' = ρ₀ <;> by_cases h2 : L' = L
    · subst h1 h2; simp [hL]
    · rw [ind_false fun h => h2 h.1]; simp [h2]
    · rw [ind_true ⟨h2, hL⟩]; simp [h1]
    · rw [ind_false fun h => h2 h.1]; simp [h1]
  | cons x τ ih =>
    rw [trace_cons, tsum_prod']
    simp only [Impl.record_apply_some]
    by_cases hlt : (L x.o).length < q x.o
    · set U := Function.update L x.o (L x.o ++ [x.ans]) with hUdef
      have hU : ∀ k, (U k).length ≤ q k := by
        intro k
        by_cases hk : k = x.o
        · subst hk; simp [U]; omega
        · simp [U, Function.update_of_ne hk, hL k]
      have hUL : (fun k => U k ++ ansLog τ k) = fun k => L k ++ ansLog (x :: τ) k := by
        funext k
        rw [ansLog_cons]
        by_cases hk : x.o = k
        · subst hk; simp [U]
        · simp [U, Function.update_of_ne (Ne.symm hk), hk]
      have hsum : ∀ ρ₁, (∑' L₁, ind ((L x.o).length < q x.o ∧
          L₁ = U) * J x.o x.arg ρ₀ (some (x.ans, ρ₁)) *
          trace (J.record q) (ρ₁, L₁) τ (ρ', L')) =
          J x.o x.arg ρ₀ (some (x.ans, ρ₁)) * trace (J.record q) (ρ₁, U) τ (ρ', L') := by
        intro ρ₁
        rw [tsum_eq_single U]
        · rw [ind_true ⟨hlt, rfl⟩, one_mul]
        · intro L₁ hne
          rw [ind_false fun h => hne h.2, zero_mul, zero_mul]
      have hUL' : ∀ k, U k ++ ansLog τ k = L k ++ ansLog (x :: τ) k := fun k => congrFun hUL k
      simp_rw [hsum, ih hU, hUL, hUL', ← mul_assoc]
      rw [ENNReal.tsum_mul_right, trace_cons]
    · have h0 : ∀ ρ₁ L₁, ind ((L x.o).length < q x.o ∧
          L₁ = Function.update L x.o (L x.o ++ [x.ans])) * J x.o x.arg ρ₀ (some (x.ans, ρ₁)) *
          trace (J.record q) (ρ₁, L₁) τ (ρ', L') = 0 := by
        intro ρ₁ L₁
        rw [ind_false fun h => hlt h.1]; simp
      simp only [h0, tsum_zero]
      rw [ind_false, mul_zero]
      rintro ⟨-, hk⟩
      have := hk x.o
      rw [ansLog_cons, ite_eq_left_of_eq_true _ _ (eq_true rfl), List.length_append,
        List.length_cons] at this
      omega

/-- **The record's expectation law.** An expectation against the record is one against `J`,
with the log replaced by the initial log plus the transcript's answers and the cut to the
transcripts that fit. When every terminating run makes at most `q k` calls to `k` (from a
worst-case bound: calls ≤ time), the indicator is `1` on the support. -/
theorem wpT_record [DecidableEq κ] {SJ : OSpec κ} {C : CostModel} (J : Impl κ ρ w)
    (q : κ → ℕ) (c : Stmt κ w) (s : State w) (ρ₀ : ρ) {L : κ → List (List (Word w))}
    (hL : ∀ k, (L k).length ≤ q k)
    (f : Transcript κ w → Outcome w → ρ × (κ → List (List (Word w))) → ℝ≥0∞) :
    wpT SJ (J.record q) C c s (ρ₀, L) f =
      wpT SJ J C c s ρ₀ (fun τ r ρ' =>
        ind (∀ k, (L k ++ ansLog τ k).length ≤ q k) *
          f τ r (ρ', fun k => L k ++ ansLog τ k)) := by
  classical
  unfold wpT
  congr 1; funext τ
  rw [tsum_prod']
  congr 1; funext ρ'
  simp_rw [trace_record J q hL]
  rw [tsum_eq_single (fun k => L k ++ ansLog τ k)]
  · by_cases hfit : ∀ k, (L k ++ ansLog τ k).length ≤ q k
    · rw [ind_true ⟨rfl, hfit⟩, ind_true hfit, mul_one]
      simp_rw [one_mul]
    · rw [ind_false fun h => hfit h.2, ind_false hfit]
      simp only [mul_zero, zero_mul]
      cases res SJ C c s τ <;> simp [ev]
  · intro L' hne
    rw [ind_false fun h => hne h.1, mul_zero, zero_mul]

/-! ## Triples from sure facts -/

section sure

variable {S : OSpec ι} {I : Impl ι σ w} {C : CostModel}

/-- **Almost-sure termination plus a worst-case bound is a triple.** Mass one on the
postcondition, and worst-case time and memory over every terminating run. -/
theorem ProbTriple.of_mass_bound {P : State w → σ → Prop} {Q : State w → σ → Prop}
    {c : Stmt ι w} {P' : State w → Prop} {T : ℕ} {D M : ℤ}
    (hm : ∀ s σ₀, P s σ₀ → wp S I C c s σ₀ (fun r σ' => ind (Q r.1 σ')) = 1)
    (hB : c.Bound S C P' T D M) (hP : ∀ s σ₀, P s σ₀ → P' s) :
    ProbTriple S I C P c Q T D M := by
  intro s σ₀ hs
  refine ⟨le_antisymm (wp_le_one fun _ _ => ind_le_one _) ?_, ?_⟩
  · rw [← hm s σ₀ hs]
    refine wpT_mono_support fun τ r σ' he _ => ind_mono fun hq => ?_
    obtain ⟨-, hd, hp⟩ := hB s τ _ _ _ _ (hP s σ₀ hs) he
    exact ⟨hq, hd, hp⟩
  · calc wp S I C c s σ₀ (fun r _ => (r.2.1 : ℝ≥0∞)) ≤ wp S I C c s σ₀ (fun _ _ => (T : ℝ≥0∞)) :=
          wpT_mono_support fun τ r σ' he _ => by
            show (r.2.1 : ℝ≥0∞) ≤ T
            exact_mod_cast (hB s τ _ _ _ _ (hP s σ₀ hs) he).1
      _ ≤ T := wp_const_le _

/-- **Deterministic code.** A run with the empty transcript from every precondition state
gives a triple with that run's resources. -/
theorem ProbTriple.of_exec {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ∀ s σ₀, P s σ₀ → ∃ s' t d p, Exec S C c s [] s' t d p ∧ Q s' σ₀ ∧ d ≤ D ∧ p ≤ M ∧
      (t : ℝ≥0∞) ≤ T) :
    ProbTriple S I C P c Q T D M := by
  intro s σ₀ hs
  obtain ⟨s', t, d, p, he, hq, hd, hp, ht⟩ := h s σ₀ hs
  refine ⟨?_, ?_⟩
  · rw [wp_of_exec_nil (r := (s', t, d, p)) he]; exact ind_true ⟨hq, hd, hp⟩
  · rw [wp_of_exec_nil (r := (s', t, d, p)) he]; exact ht

/-- Deterministic code in front, for an observable of the final state: the expectation
moves to the state the code leaves. -/
theorem wp_seq_of_exec_nil {c₁ c₂ : Stmt ι w} {s s₁ : State w} {t₁ : ℕ} {d₁ p₁ : ℤ}
    (he : Exec S C c₁ s [] s₁ t₁ d₁ p₁) (σ₀ : σ) (G : State w → σ → ℝ≥0∞) :
    wp S I C (c₁ ;; c₂) s σ₀ (fun r σ' => G r.1 σ') = wp S I C c₂ s₁ σ₀ (fun r σ' => G r.1 σ') := by
  rw [wp_seq, wp_of_exec_nil (r := (s₁, t₁, d₁, p₁)) he]
  rfl

/-- **Zero expectation pins the support.** If an observable has expectation zero, it
vanishes on every run the implementation gives positive weight. -/
theorem wpT_eq_zero_imp {c : Stmt ι w} {s s' : State w} {σ₀ σ' : σ} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} {f : Transcript ι w → Outcome w → σ → ℝ≥0∞}
    (h0 : wpT S I C c s σ₀ f = 0) (he : Exec S C c s τ s' t d p) (ht : trace I σ₀ τ σ' ≠ 0) :
    f τ (s', t, d, p) σ' = 0 := by
  unfold wpT at h0
  have h1 := tsum_eq_zero_iff.mp (tsum_eq_zero_iff.mp h0 τ) σ'
  rw [res_of_exec he, ev_some] at h1
  exact (mul_eq_zero.mp h1).resolve_left ht

end sure

/-- **Ghost tracking from the per-call equation.** In a world with stateless oracles that
give every run positive weight (the uniform tape), a handler satisfying the per-call
equation moves its abstraction only along the support of the abstract oracle: every run of
an expansion steps `α` by an answer `J` can give. This turns the distributional half of
`Implements` into the run-level facts `Exec.subst_sim_track` consumes. -/
theorem HandlerTracks.of_dist {S : OSpec ι} {I : Impl ι Unit w} {C : CostModel}
    {SJ : OSpec κ} {J : Impl κ ρ w} {h : Handler ι κ w} {F : Footprint}
    {α : State w → Unit → ρ} {Inv : State w → Prop} (hα : ∀ s s', F.AgreeOn s s' → α s () = α s' ())
    (hdist : ∀ k dsts args, CallSite F SJ k dsts args → ∀ s, Inv s →
      ∀ φ : List (Word w) → ρ → ℝ≥0∞,
        wp S I C (h k dsts args) s () (fun r σ' => φ (dsts.map r.1.regs) (α r.1 σ')) =
          J.callExp SJ k (args.map s.regs) (α s ()) φ)
    (hpos : ∀ {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ},
      Exec S C c s τ s' t d p → trace I () τ () ≠ 0)
    {step : ρ → Query κ w → ρ → Prop}
    (hsupp : ∀ k x ρ₀ a ρ', J k x ρ₀ (some (a, ρ')) ≠ 0 → a.length = SJ.cod k →
      step ρ₀ ⟨k, x, a⟩ ρ') :
    HandlerTracks S C SJ h F Inv (fun s => α s ()) step := by
  classical
  refine ⟨hα, fun k dsts args cs s τ s' t d p hs he => ?_⟩
  by_contra hn
  let φ : List (Word w) → ρ → ℝ≥0∞ := fun a ρ' =>
    ind (¬ step (α s ()) ⟨k, args.map s.regs, a⟩ ρ')
  have h0 : J.callExp SJ k (args.map s.regs) (α s ()) φ = 0 := by
    rw [Impl.callExp_eq_tsum]
    refine tsum_eq_zero_iff.mpr fun a => tsum_eq_zero_iff.mpr fun ρ' => ?_
    by_cases hJ : J k (args.map s.regs) (α s ()) (some (a, ρ')) = 0
    · rw [hJ, zero_mul]
    by_cases hl : a.length = SJ.cod k
    · rw [show φ a ρ' = 0 from ind_false (not_not.mpr (hsupp _ _ _ _ _ hJ hl)), mul_zero,
        mul_zero]
    · rw [ind_false hl, zero_mul, mul_zero]
  rw [← hdist k dsts args cs s hs φ] at h0
  have := wpT_eq_zero_imp h0 he (hpos he)
  simp only [φ] at this
  exact absurd this (by rw [ind_true hn]; exact one_ne_zero)


/-! ## Adversaries as code -/

/-- **An adversary's contract.** The adversary is code `A : Stmt κ w`, used only through:

* `bound`: worst-case time `T`, net `D` and peak `M` over every answer, so it holds against
  every oracle an extractor links, replaying ones included (and, under D1, bounds the calls
  by `T`);
* `ast`: almost-sure termination with postcondition `Q` against *every* lossless
  implementation of its interface.

`P` and `Q` are the adversary's own pre- and postconditions. An expected-time bound proved
against one ideal oracle would say nothing about a rewound run, whose answers are correlated
with the first run's; this contract is what survives rewinding. -/
structure Stmt.AdvContract (SA : OSpec κ) (C : CostModel) (P Q : State w → Prop)
    (A : Stmt κ w) (T : ℕ) (D M : ℤ) : Prop where
  bound : A.Bound SA C P T D M
  ast : ∀ (ρ : Type) (J : Impl κ ρ w), J.Lossless SA → ∀ s ρ₀, P s →
    wp SA J C A s ρ₀ (fun r _ => ind (Q r.1)) = 1

section contract

variable {SA : OSpec κ} {C : CostModel} {P Q : State w → Prop} {A : Stmt κ w} {T : ℕ}
  {D M : ℤ}

/-- The adversary's triple against any lossless oracle. -/
theorem Stmt.AdvContract.probTriple (hA : A.AdvContract SA C P Q T D M) {J : Impl κ ρ w}
    (hJ : J.Lossless SA) :
    ProbTriple SA J C (fun s _ => P s) A (fun s _ => Q s) T D M :=
  ProbTriple.of_mass_bound (fun s ρ₀ hs => hA.ast ρ J hJ s ρ₀ hs) hA.bound fun _ _ h => h

/-- The adversary's triple against a lossless oracle with an answer log of capacity at
least `T` per port, from the empty log: the worst-case bound keeps the log from filling. -/
theorem Stmt.AdvContract.probTriple_record [DecidableEq κ] (hA : A.AdvContract SA C P Q T D M)
    {J : Impl κ ρ w} (hJ : J.Lossless SA) {q : κ → ℕ} (hq : ∀ k, T ≤ q k) :
    ProbTriple SA (J.record q) C (fun s st => P s ∧ st.2 = fun _ => []) A (fun s _ => Q s)
      T D M := by
  refine ProbTriple.of_mass_bound (fun s st hs => ?_) hA.bound fun _ _ h => h.1
  obtain ⟨ρ₀, L⟩ := st
  obtain ⟨hP, hL⟩ := hs
  change L = _ at hL
  subst hL
  rw [wp, wpT_record J q A s ρ₀ (fun _ => by simp), ← hA.ast ρ J hJ s ρ₀ hP]
  refine wpT_congr fun τ r ρ' he => ?_
  have hfit : ∀ k, (([] : List (List (Word w))) ++ ansLog τ k).length ≤ q k := fun k => by
    rw [List.nil_append]
    exact (length_ansLog_le τ k).trans
      (he.length_le_time.trans ((hA.bound s τ _ _ _ _ hP he).1.trans (hq k)))
  rw [ind_true hfit, one_mul]

end contract

end Caliper
