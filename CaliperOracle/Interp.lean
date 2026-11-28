import CaliperOracle.Logic

/-!
# Reference interpreter

The executable semantics of the oracle prototype (design of record `docs/design/oracles.md` §6,
R6). `run S C H fuel c s st` executes `c` from machine state `s` against a deterministic
implementation `H : DImpl ι σ w` started in hidden state `st`. It returns the final machine
state, the final hidden state, the **transcript** of oracle calls, and the time, net and
peak memory, or `none`.

* **Same machine as `Exec`.** Every arm is the matching `Exec` rule read as a function.
  In particular the query arm checks the arity discipline (G1) exactly as `Exec.query`
  does: `args.length = S.dom o`, `dsts.length = S.cod o` and `dsts.Nodup` before calling,
  `ans.length = S.cod o` after. A failed check, an oracle abort (`H` returns `none`), an
  out-of-range buffer access, a `memPush` without capacity, and running out of fuel all
  give `none`.
* **Sound and complete.** `run_sound`: a result is a derivation of `Exec` with the recorded
  transcript, and `H` gives that transcript weight one. `run_complete`: every derivation
  whose transcript `H` can produce is found with enough fuel. `run_mono`: more fuel never
  changes a result. Fuel is an interpreter artifact; no cost is derived from it.
* **Replay certificates.** `Exec` mentions no implementation, so a recorded transcript
  certifies the run under *any* implementation that accepts it with weight one
  (`wpT_of_run_cert`): the interpreter can be run against a reference implementation and
  its transcript checked against a lowered one. In particular `wp` against `H` itself is a
  point evaluation at the interpreter's result (`wpT_of_run`).
* **Randomized implementations** run through a seeded `DImpl` (a coin tape in the hidden
  state, e.g. the cursor implementation `tapeDemo` below).
-/

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)
open scoped ENNReal

variable {ι σ : Type} {w : ℕ}

/-! ## The interpreter -/

/-- The result of a run: final machine state, final hidden state, transcript, time, net
and peak memory change. -/
abbrev RunResult (ι σ : Type) (w : ℕ) := State w × σ × Transcript ι w × ℕ × ℤ × ℤ

/-- The reference interpreter. `fuel` bounds the recursion depth (every recursive call
consumes one unit); `none` means "out of fuel", a fault (an ill-shaped call, an
out-of-range buffer access, a `memPush` without capacity), or an oracle abort. -/
def run (S : OSpec ι) (C : OCost ι) (H : DImpl ι σ w) :
    ℕ → Stmt ι w → State w → σ → Option (RunResult ι σ w)
  | 0, _, _, _ => none
  | f + 1, c, s, st =>
    match c with
    | .skip => some (s, st, [], 0, 0, 0)
    | .seq c₁ c₂ => do
        let (s₁, st₁, τ₁, t₁, d₁, p₁) ← run S C H f c₁ s st
        let (s₂, st₂, τ₂, t₂, d₂, p₂) ← run S C H f c₂ s₁ st₁
        some (s₂, st₂, τ₁ ++ τ₂, t₁ + t₂, d₁ + d₂, max p₁ (d₁ + p₂))
    | .imm d v => some (s.setReg d v, st, [], C.imm, 0, 0)
    | .query o dsts args =>
        if args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup then
          match H o (args.map s.regs) st with
          | some (a, st') =>
            if a.length = S.cod o then
              some (s.setRegs dsts a, st', [(⟨o, args.map s.regs, a⟩ : Query ι w)],
                C.query o, (0 : ℤ), (0 : ℤ))
            else none
          | none => none
        else none
    | .mov d a => some (s.setReg d (s.regs a), st, [], C.mov, 0, 0)
    | .un op d a => some (s.setReg d (op.eval (s.regs a)), st, [], C.un op, 0, 0)
    | .bin op d a b =>
        some (s.setReg d (op.eval (s.regs a) (s.regs b)), st, [], C.bin op, 0, 0)
    | .memAlloc b n =>
        some (s.allocBuf b (s.regs n).toNat, st, [],
          C.memAlloc + (s.regs n).toNat * C.allocPerWord,
          ((s.regs n).toNat : ℤ) - (s.caps b : ℤ),
          max (((s.regs n).toNat : ℤ) - (s.caps b : ℤ)) 0)
    | .memAllocI b n =>
        some (s.allocBuf b n, st, [], C.memAlloc + n * C.allocPerWord,
          (n : ℤ) - (s.caps b : ℤ), max ((n : ℤ) - (s.caps b : ℤ)) 0)
    | .memFree b => some (s.allocBuf b 0, st, [], C.memFree, -(s.caps b : ℤ), 0)
    | .memLen d b =>
        some (s.setReg d (BitVec.ofNat w (s.bufs b).size), st, [], C.memLen, 0, 0)
    | .memLoad d b i =>
        if h : (s.regs i).toNat < (s.bufs b).size then
          some (s.setReg d (s.bufs b)[(s.regs i).toNat], st, [], C.memLoad, 0, 0)
        else none
    | .memStore b i src =>
        if h : (s.regs i).toNat < (s.bufs b).size then
          some (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) h), st, [],
            C.memStore, 0, 0)
        else none
    | .memPush b src =>
        if (s.bufs b).size < s.caps b then
          some (s.setBuf b ((s.bufs b).push (s.regs src)), st, [], C.memPush, 0, 0)
        else none
    | .memPop b => some (s.setBuf b (s.bufs b).pop, st, [], C.memPop, 0, 0)
    | .ifNZ c thn els =>
        if s.regs c = 0 then do
          let (s', st', τ, t, d, p) ← run S C H f els s st
          some (s', st', τ, C.branch + t, d, p)
        else do
          let (s', st', τ, t, d, p) ← run S C H f thn s st
          some (s', st', τ, C.branch + t, d, p)
    | .whileNZ g cc b => do
        let (s₁, st₁, τg, tg, dg, pg) ← run S C H f g s st
        if s₁.regs cc = 0 then
          some (s₁, st₁, τg, tg + C.branch, dg, pg)
        else do
          let (s₂, st₂, τb, tb, db, pb) ← run S C H f b s₁ st₁
          let (s₃, st₃, τl, tl, dl, pl) ← run S C H f (.whileNZ g cc b) s₂ st₂
          some (s₃, st₃, τg ++ τb ++ τl, tg + C.branch + tb + tl, dg + db + dl,
            max pg (dg + max pb (db + pl)))

variable {S : OSpec ι} {C : OCost ι} {H : DImpl ι σ w}

@[simp] theorem run_zero (c : Stmt ι w) (s : State w) (st : σ) :
    run S C H 0 c s st = none := rfl

/-- The query arm, spelled out: the three call-site checks, the call, the answer-length
check. -/
theorem run_query (f : ℕ) (o : ι) (dsts args : List Reg) (s : State w) (st : σ) :
    run S C H (f + 1) (.query o dsts args) s st =
      if args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup then
        match H o (args.map s.regs) st with
        | some (a, st') =>
          if a.length = S.cod o then
            some (s.setRegs dsts a, st', [(⟨o, args.map s.regs, a⟩ : Query ι w)],
              C.query o, (0 : ℤ), (0 : ℤ))
          else none
        | none => none
      else none := rfl

/-! ## Soundness -/

/-- Soundness, in replay form: a result is an `Exec` derivation with the recorded
transcript, and replaying that transcript against `H` reproduces the final hidden state. -/
theorem run_sound_replay : ∀ (f : ℕ) {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ},
    run S C H f c s st = some (s', st', τ, t, d, p) →
      Exec S C c s τ s' t d p ∧ H.replay st τ = some st' := by
  intro f
  induction f with
  | zero => intro c s s' st st' τ t d p h; cases h
  | succ f ih =>
    intro c s s' st st' τ t d p h
    match c with
    | .skip =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.skip, rfl⟩
    | .seq c₁ c₂ =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, h⟩ := h
      simp only at h
      obtain ⟨⟨s₂, st₂, τ₂, t₂, d₂, p₂⟩, h₂, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨e₁, r₁⟩ := ih h₁
      obtain ⟨e₂, r₂⟩ := ih h₂
      exact ⟨.seq e₁ e₂, by rw [DImpl.replay_append, r₁, Option.bind_some, r₂]⟩
    | .imm d v =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.imm, rfl⟩
    | .query o dsts args =>
      rw [run_query] at h
      split at h
      · rename_i hc
        obtain ⟨ha, hd, hn⟩ := hc
        split at h
        · rename_i a st₁ hH
          split at h
          · rename_i hl
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
            refine ⟨.query ha hd hn hl, ?_⟩
            simp [DImpl.replay_cons, hH]
          · cases h
        · cases h
      · cases h
    | .mov d a =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.mov, rfl⟩
    | .un op d a =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.un, rfl⟩
    | .bin op d a b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.bin, rfl⟩
    | .memAlloc b n =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memAlloc, rfl⟩
    | .memAllocI b n =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memAllocI, rfl⟩
    | .memFree b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memFree, rfl⟩
    | .memLen d b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memLen, rfl⟩
    | .memLoad d b i =>
      simp only [run] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.memLoad ‹_›, rfl⟩
      · cases h
    | .memStore b i src =>
      simp only [run] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.memStore ‹_›, rfl⟩
      · cases h
    | .memPush b src =>
      simp only [run] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.memPush ‹_›, rfl⟩
      · cases h
    | .memPop b =>
      simp only [run, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨.memPop, rfl⟩
    | .ifNZ r thn els =>
      simp only [run] at h
      split at h <;> rename_i hc
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, h⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨e₁, r₁⟩ := ih h₁
        exact ⟨.ifNZ_false hc e₁, r₁⟩
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨⟨s₁, st₁, τ₁, t₁, d₁, p₁⟩, h₁, h⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨e₁, r₁⟩ := ih h₁
        exact ⟨.ifNZ_true hc e₁, r₁⟩
    | .whileNZ g r b =>
      simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨s₁, st₁, τg, tg, dg, pg⟩, hg, h⟩ := h
      obtain ⟨eg, rg⟩ := ih hg
      dsimp only at h
      split at h <;> rename_i hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨.while_done eg hc, rg⟩
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨s₂, st₂, τb, tb, db, pb⟩, hb, h⟩ := h
        obtain ⟨⟨s₃, st₃, τl, tl, dl, pl⟩, hl, h⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨eb, rb⟩ := ih hb
        obtain ⟨el, rl⟩ := ih hl
        refine ⟨.while_step eg hc eb el, ?_⟩
        rw [DImpl.replay_append, DImpl.replay_append, rg, Option.bind_some, rb,
          Option.bind_some, rl]

/-- **Interpreter soundness** (CRITICAL), independent of the implementation on the `Exec`
side: anything the interpreter computes is a real execution with exactly the reported
costs and the recorded transcript, and `H` gives that transcript weight one. -/
theorem run_sound {f : ℕ} {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p)) :
    Exec S C c s τ s' t d p ∧ trace H.toImpl st τ st' = 1 := by
  obtain ⟨he, hr⟩ := run_sound_replay f h
  exact ⟨he, (trace_toImpl_eq_one_iff H st st' τ).mpr hr⟩

/-! ## Fuel monotonicity -/

/-- **Fuel monotonicity** (CRITICAL): increasing fuel cannot change or lose a result. -/
theorem run_mono {f g : ℕ} (hfg : f ≤ g) {c : Stmt ι w} {s : State w} {st : σ}
    {r : RunResult ι σ w} (h : run S C H f c s st = some r) :
    run S C H g c s st = some r := by
  induction f generalizing g c s st r with
  | zero => simp at h
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      have hfg' : f ≤ g := by omega
      cases c with
      | seq c₁ c₂ =>
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨r₁, h₁, r₂, h₂, hr⟩ := h
        exact ⟨r₁, ih hfg' h₁, r₂, ih hfg' h₂, hr⟩
      | ifNZ r thn els =>
        simp only [run] at h ⊢
        split at h <;> rename_i hc
        all_goals simp only [hc, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        all_goals obtain ⟨r', hr', heq⟩ := h; exact ⟨r', ih hfg' hr', heq⟩
      | whileNZ guard r body =>
        simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨rg, hg, h⟩ := h
        refine ⟨rg, ih hfg' hg, ?_⟩
        split at h <;> rename_i hc
        · simp only [hc, ↓reduceIte]; exact h
        · simp only [hc, ↓reduceIte]
          simp only [Option.bind_eq_some_iff] at h ⊢
          obtain ⟨rb, hb, rl, hl, heq⟩ := h
          exact ⟨rb, ih hfg' hb, rl, ih hfg' hl, heq⟩
      | _ => exact h

/-- Two results at different fuels agree. -/
theorem run_agree {f g : ℕ} {c : Stmt ι w} {s : State w} {st : σ} {r r' : RunResult ι σ w}
    (h : run S C H f c s st = some r) (h' : run S C H g c s st = some r') : r = r' := by
  have := run_mono (le_max_left f g) h
  rw [run_mono (le_max_right f g) h'] at this
  exact (Option.some.inj this).symm

/-! ## Completeness -/

/-- Completeness, in replay form: an execution whose transcript `H` replays is found by the
interpreter with enough fuel. -/
theorem run_complete_replay {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (he : Exec S C c s τ s' t d p) :
    ∀ {st st' : σ}, H.replay st τ = some st' →
      ∃ f, run S C H f c s st = some (s', st', τ, t, d, p) := by
  induction he with
  | skip => intro st st' hr; cases hr; exact ⟨1, rfl⟩
  | seq _ _ ih₁ ih₂ =>
    intro st st' hr
    rw [DImpl.replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨st₁, hr₁, hr₂⟩ := hr
    obtain ⟨f₁, h₁⟩ := ih₁ hr₁
    obtain ⟨f₂, h₂⟩ := ih₂ hr₂
    refine ⟨max f₁ f₂ + 1, ?_⟩
    simp only [run, run_mono (le_max_left f₁ f₂) h₁, run_mono (le_max_right f₁ f₂) h₂,
      Option.bind_eq_bind, Option.bind_some]
  | @query o dsts args s ans ha hd hn hans =>
    intro st st' hr
    rw [DImpl.replay_cons] at hr
    refine ⟨1, ?_⟩
    rw [run_query, ite_eq_left_iff.mpr (fun h => absurd ⟨ha, hd, hn⟩ h)]
    rcases hH : H o (args.map s.regs) st with _ | ⟨a, st₁⟩
    · simp only [hH] at hr; cases hr
    · simp only [hH] at hr
      split at hr
      · rename_i haa
        subst haa
        simp only [DImpl.replay_nil, Option.some.injEq] at hr
        subst hr
        simp [hans]
      · cases hr
  | ifNZ_true hc _ ih =>
    intro st st' hr
    obtain ⟨f, h⟩ := ih hr
    refine ⟨f + 1, ?_⟩
    simp only [run, ite_eq_right hc, h, Option.bind_eq_bind, Option.bind_some]
  | ifNZ_false hc _ ih =>
    intro st st' hr
    obtain ⟨f, h⟩ := ih hr
    refine ⟨f + 1, ?_⟩
    simp only [run, hc, ↓reduceIte, h, Option.bind_eq_bind, Option.bind_some]
  | while_done _ hc ih =>
    intro st st' hr
    obtain ⟨f, h⟩ := ih hr
    refine ⟨f + 1, ?_⟩
    simp only [run, h, Option.bind_eq_bind, Option.bind_some, hc, ↓reduceIte]
  | while_step _ hc _ _ ihg ihb ihl =>
    intro st st' hr
    rw [DImpl.replay_append, DImpl.replay_append, Option.bind_eq_some_iff] at hr
    obtain ⟨st₂, hr₁₂, hr₃⟩ := hr
    rw [Option.bind_eq_some_iff] at hr₁₂
    obtain ⟨st₁, hr₁, hr₂⟩ := hr₁₂
    obtain ⟨fg, hg⟩ := ihg hr₁
    obtain ⟨fb, hb⟩ := ihb hr₂
    obtain ⟨fl, hl⟩ := ihl hr₃
    refine ⟨max fg (max fb fl) + 1, ?_⟩
    simp only [run, run_mono (by omega : fg ≤ max fg (max fb fl)) hg,
      run_mono (by omega : fb ≤ max fg (max fb fl)) hb,
      run_mono (by omega : fl ≤ max fg (max fb fl)) hl,
      Option.bind_eq_bind, Option.bind_some, ite_eq_right hc]
  | _ => intro st st' hr; cases hr; exact ⟨1, by simp [run, *]⟩

/-- **Interpreter completeness**: every execution whose transcript `H` can produce (with
positive, hence unit, weight) is found by the interpreter with enough fuel. -/
theorem run_complete {c : Stmt ι w} {s s' : State w} {st st' : σ} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (he : Exec S C c s τ s' t d p) (ht : trace H.toImpl st τ st' ≠ 0) :
    ∃ f, run S C H f c s st = some (s', st', τ, t, d, p) := by
  classical
  have hr : H.replay st τ = some st' := by
    rw [trace_toImpl] at ht
    by_contra hr
    exact ht (ite_eq_right_iff.mpr fun h => absurd h hr)
  exact run_complete_replay he hr

/-- With enough fuel the interpreter's result is fixed from then on. -/
theorem run_eventually {c : Stmt ι w} {s s' : State w} {st st' : σ} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (he : Exec S C c s τ s' t d p) (ht : trace H.toImpl st τ st' ≠ 0) :
    ∃ n, ∀ f, n ≤ f → run S C H f c s st = some (s', st', τ, t, d, p) := by
  obtain ⟨n, hn⟩ := run_complete he ht
  exact ⟨n, fun _ hf => run_mono hf hn⟩

/-! ## Consequences for the logic -/

/-- The outcome `res` of the recorded transcript is the interpreter's result. -/
theorem res_of_run {f : ℕ} {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p)) :
    res S C c s τ = some (s', t, d, p) :=
  res_of_exec (run_sound h).1

/-- **Replay certificate.** A transcript recorded against `H` certifies the run under any
implementation `I` that gives it weight one: `wpT` against `I` is the point evaluation at
the interpreter's outcome. (`Exec` mentions no implementation; `I` need not be `H`.) -/
theorem wpT_of_run_cert {σ' : Type} {I : Impl ι σ' w} {f : ℕ} {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p)) {σ₀ σ₁ : σ'}
    (ht : trace I σ₀ τ σ₁ = 1) (g : Transcript ι w → Outcome w → σ' → ℝ≥0∞) :
    wpT S I C c s σ₀ g = g τ (s', t, d, p) σ₁ :=
  wpT_of_trace_eq_one (r := (s', t, d, p)) (run_sound h).1 ht g

/-- Against the interpreter's own implementation, `wpT` is the point evaluation at the
interpreter's result. -/
theorem wpT_of_run {f : ℕ} {c : Stmt ι w} {s s' : State w} {st st' : σ}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : run S C H f c s st = some (s', st', τ, t, d, p))
    (g : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S H.toImpl C c s st g = g τ (s', t, d, p) st' :=
  wpT_of_run_cert h (run_sound h).2 g

/-- A `TripleD` can be established by running: if, from every precondition state, some fuel
makes the interpreter return a result meeting the postcondition and the bounds, the triple
holds. -/
theorem TripleD.of_run {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℕ} {D M : ℤ}
    (h : ∀ s st, P s st → ∃ f s' st' τ t d p,
      run S C H f c s st = some (s', st', τ, t, d, p) ∧ Q s' st' ∧ t ≤ T ∧ d ≤ D ∧ p ≤ M) :
    TripleD S C H P c Q T D M := by
  intro s st hs
  obtain ⟨f, s', st', τ, t, d, p, hr, hq, ht, hd, hp⟩ := h s st hs
  obtain ⟨he, htr⟩ := run_sound hr
  exact ⟨τ, s', st', t, d, p, he, htr, hq, ht, hd, hp⟩

/-! ## Demos

Everything below is checked by `decide`, i.e. by evaluating the interpreter in the
kernel. -/

section Demos

/-- One port, the counter: no arguments, one answer word, the call count. -/
def ctrSpec : OSpec Unit := ⟨fun _ => 0, fun _ => 1⟩

/-- A counter oracle: answers its hidden call count and increments it. -/
def ctrD (w : ℕ) : DImpl Unit ℕ w := fun _ _ n => some ([BitVec.ofNat w n], n + 1)

/-- Two counter calls, then their sum: `r0 ← ctr(); r1 ← ctr(); r2 ← r0 + r1`. -/
def ctrProg : Stmt Unit 8 :=
  .seq (.query () [0] []) (.seq (.query () [1] []) (.bin .add 2 0 1))

/-- Starting the counter at 5: registers 5, 6 and 11; the counter ends at 7; the
transcript records two calls with answers 5 and 6; time is two unit-price calls plus one
add. -/
example : (run ctrSpec OCost.unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
    (fun r => ((r.1.regs 0).toNat, (r.1.regs 1).toNat, (r.1.regs 2).toNat, r.2.1,
      r.2.2.2.1)) =
      some (5, 6, 11, 7, 3) := by
  decide

/-- The run is memory-neutral: net and peak change `0`. -/
example : (run ctrSpec OCost.unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
    (fun r => r.2.2.2.2) = some (0, 0) := by
  decide

/-- The recorded transcript of the same run. -/
example : (run ctrSpec OCost.unit (ctrD 8) 10 ctrProg (State.init 8) 5).map
    (fun r => r.2.2.1) = some [⟨(), [], [5]⟩, ⟨(), [], [6]⟩] := by
  decide

/-- Per-port prices are honoured: at price 4 per call the same run costs 9. -/
example : (run ctrSpec { (OCost.unit : OCost Unit) with query := fun _ => 4 } (ctrD 8) 10
    ctrProg (State.init 8) 0).map (fun r => r.2.2.2.1) = some 9 := by
  decide

/-- Arity is checked like `Exec`: a call with one argument register to a 0-argument port
faults. -/
example : run ctrSpec OCost.unit (ctrD 8) 10 (.query () [0] [3] : Stmt Unit 8)
    (State.init 8) 0 = none := by decide

/-- A call with the wrong number of destinations faults. -/
example : run ctrSpec OCost.unit (ctrD 8) 10 (.query () [0, 1] [] : Stmt Unit 8)
    (State.init 8) 0 = none := by decide

/-- A repeated destination faults, even when the lengths match (here a two-word port). -/
example : run ⟨fun _ => 0, fun _ => 2⟩ OCost.unit
    (fun _ _ n => some ([BitVec.ofNat 8 n, 0], n + 1) : DImpl Unit ℕ 8) 10
    (.query () [0, 0] [] : Stmt Unit 8) (State.init 8) 0 = none := by decide

/-- An answer of the wrong length faults: no silent truncation, no stale register. -/
example : run ctrSpec OCost.unit
    (fun _ _ n => some ([0, 0], n) : DImpl Unit ℕ 8) 10
    (.query () [0] [] : Stmt Unit 8) (State.init 8) 0 = none := by decide

/-- An oracle abort is a fault. -/
example : run ctrSpec OCost.unit (fun _ _ _ => none : DImpl Unit ℕ 8) 10
    (.query () [0] [] : Stmt Unit 8) (State.init 8) 0 = none := by decide

/-- A two-argument port (a toy compression function `h(x, y) = x * y + 1`) that keeps a call
log in its hidden state. -/
def mulD : DImpl Unit (List (List (Word 8))) 8 := fun _ x log =>
  match x with
  | [a, b] => some ([a * b + 1], log ++ [x])
  | _ => none

/-- `r2 ← h(r0, r1)` with `r0 = 3`, `r1 = 4`: answer 13, the log records the arguments. -/
example : (run ⟨fun _ => 2, fun _ => 1⟩ OCost.unit mulD 10
    (.seq (.imm 0 3) (.seq (.imm 1 4) (.query () [2] [0, 1])) : Stmt Unit 8)
    (State.init 8) []).map (fun r => (r.1.regs 2, r.2.1)) = some (13, [[3, 4]]) := by
  decide

/-- The old random tape as a seeded deterministic implementation: the hidden state is the
cursor. -/
def tapeDemo (tape : ℕ → Word 1) : DImpl TapeOp ℕ 1 := fun _ _ pos => some ([tape pos], pos + 1)

/-- `retryZero` over the tape port, on a tape with three ones before the first zero: the
cursor ends at 4, four calls are recorded, and the loop takes four guard calls plus four
branch tests (eight units). -/
example : (run tapeSpec OCost.unit (tapeDemo fun i => if i < 3 then 1 else 0) 20
    (.whileNZ (Stmt.rand 0) 0 .skip : Stmt TapeOp 1) (State.init 1) 0).map
    (fun r => ((r.1.regs 0).toNat, r.2.1, r.2.2.1.length, r.2.2.2.1)) =
      some (0, 4, 4, 8) := by decide

/-- Two oracles side by side (`DImpl.sum`): a tape call moves only the tape cursor, a
counter call only the counter. -/
example : (run (tapeSpec.sum ctrSpec) OCost.unit
    ((tapeDemo fun _ => 1).sum (ctrD 1)) 10
    (.seq (.query (.inl .rand) [0] []) (.seq (.query (.inr ()) [1] [])
      (.query (.inl .rand) [2] [])) : Stmt (TapeOp ⊕ Unit) 1)
    (State.init 1) (0, 0)).map (fun r => (r.2.1, r.2.2.1.length)) = some ((2, 1), 3) := by
  decide

end Demos

end Caliper.Oracle
