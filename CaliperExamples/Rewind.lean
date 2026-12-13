import Caliper.Link
import Caliper.Uniform

/-!
# Worked example: a rewinding extractor around arbitrary adversary code

Owner decision D3 end to end (design of record `docs/design/linking.md` §5–§6). The
adversary is **arbitrary Caliper code** `A : Stmt AdvIdx w`, a parameter of every theorem
here. It calls two oracles: `coin` (its random tape) and `hash` (`k` argument words, one
answer word). Nothing is known about `A` except its contract `Stmt.AdvContract`
(worst-case time `TA`, net `DA`, peak `MA` over every answer, and almost-sure termination
with postcondition `Q` against every lossless oracle), the decidable static discipline
(`Avoids` the extractor's footprint, `WellArity`), and that its pre- and postconditions read
only its own region.

**The hash oracle is a fresh-answer oracle, not a random oracle.** Its ideal world `advIdeal`
is stateless: every hash answer is a fresh uniform word, whatever the argument, so a
repeated query is not answered consistently. This is the answer sequence of the *general
forking lemma* (the adversary's answers `h₁, …, h_q` are independent and uniform), not a
lazily sampled random oracle (`CaliperExamples/RO.lean`, with argument-consistent answers).

The extractor `forkE nR nB TA A` is a Caliper program over the tape alone. It runs `A`
with the logging handler `logH` (coins and hash answers drawn from the tape and stored into
two log buffers, each at its fill index), rewinds (`midF`: saves the first output, restores
`A`'s registers from private copies and frees `A`'s buffers), and runs `A` again with the
replaying handler `replayH`: coins come back from the coin log by position, before and after
the fork point, while the log lasts (then fresh), and the hash answers come back from the
hash log *except the last one*: that query (the fork point) and every later hash query are
re-answered freshly from the tape.

Memory is lengths only. The setup resizes each log once to length `TA` and zeroes a fill
register per log. Logging an answer stores it at the fill index (`memStore`) and increments
the fill register; the store's bounds check (fill index below the length `TA`) is the log's
capacity check, and it fails exactly where the abstract record `Impl.record` aborts. The
logs keep their length through the rewind and the replay; the log proper is the first `fill`
entries, and the replay compares its cursors against the fill registers.

Restrictions of this example, all visible in the statements:

* the fork point is fixed at the **last** logged hash query, not an index chosen by the
  adversary;
* the adversary receives no input in buffers: its buffers must be empty at the start
  (`∀ b < nB, s.bufs b = #[]`), and the rewind frees them (`memResizeI b 0`) rather than
  restoring their contents (registers are saved and restored);
* the first run contributes a single word, register `0` (saved in `nR + 6`): its other
  registers are restored, its buffers freed, and the observable of `forkE_dist` is blind to
  the extractor's logs, so a fork answer is visible only through the adversary's output;
* `hTA : TA + 1 < 2 ^ w` keeps the replay cursors from wrapping, and the log length `TA` a
  word (the setup's resize immediate). It is stated on the time bound `TA` in cost units
  because `TA` is also the log length; only the number of calls plus one must fit in a word,
  so it is sufficient, not necessary, and harmless at `w = 64`. The logging handler alone
  needs `TA < 2 ^ w`.

Proved here, all parametric in `A`:

* **`logH_implements`, `replayH_implements`**: the two handlers implement the abstract
  oracles `logIdeal TA` (fresh uniform answers with an answer log of at most `TA` answers
  per oracle, `Impl.record`) and `replayImpl` (the Lean mirror of the replay logic), through the
  views `logView` (the first `fill` entries of each log) and `replayView` of the log buffers,
  fill registers and cursors.
* **`forkE_bound`**: worst-case time `forkTime C nR nB TA`, i.e. setup,
  `(1 + C.memStore + C.bin .add) · TA` for the logged run, the rewind and `replayK C · TA` for
  the replayed run, with net memory `2·TA + 2·DA` and peak `2·TA + max MA 0 + max DA 0`.
* **`forkE_spec`**: the extractor's `ProbTriple` against the uniform tape. It terminates
  almost surely with `A`'s postcondition, in expected (indeed worst-case) time
  `forkTime C nR nB TA`, from the linking theorem `ProbTriple.subst` applied to both runs.
* **`forkE_dist`, the law of the extractor.** For every observable of the first run's
  output and the final state (blind to the extractor's footprint), the extractor's
  expectation against the uniform tape *equals* the two-stage experiment: run `A` against
  `logIdeal TA` from the start state, then run `A` again from the same start state against
  `replayImpl`, started at the replay state of the first run's log (`replayOf`). Two
  applications of the coupling `Implements.coupled`, one per run. The fork answer is
  `replayImpl`'s fresh uniform word, independent of the first run.
* **`toyA_fork_collision`**: a consequence the copy-once extractor `noForkE` does not have
  (`noForkE_toyA_agree`). For the toy
  adversary `toyA`, whose output is `H(c) ⊕ H(input)` with the input hashed last, the first
  and second outputs agree with probability exactly `2^-8`: the fork answer is fresh. The
  extractor `noForkE` that runs `A` once and copies its output gets probability one
  (`noForkE_toyA_agree`).
* **`forkE_runs`, `forkE_forks`**: support facts only. Every terminating run of the
  extractor consists of two runs of `A` from the extractor's own start state, the second
  answered along the replay relation from the first run's log, so (by
  `Exec.agree_of_answers`, "same coins and answers, same behaviour") for every hash query
  of the first run the second run has the same interactions before it and asks the same
  hash question there. The replay relation accepts any fresh answer, including the first
  run's own, so these statements alone do not distinguish `forkE` from an extractor that
  never rewinds; the distributional content is `forkE_dist`.
* An executable run of `forkE` on the toy adversary against a fixed tape (`decide`).

Layout, with `F := Footprint.above nR nB`: the adversary owns registers `< nR` (output in
`0`) and buffers `< nB`; the extractor owns register `nR` (coin cursor), `nR + 1` (hash
cursor), `nR + 2` (the constant 1), `nR + 3` (coin log fill), `nR + 4` (scratch), `nR + 5`
(hash log fill), `nR + 6` (first output), `nR + 7 + i` (saved adversary register `i`), and
buffers `nB` (coin log) and `nB + 1` (hash log), each of length `TA` after the setup.
-/

open scoped ENNReal

namespace CaliperExamples.Rewind

open Caliper

variable {w : ℕ}

/-! ## The adversary's interface and its ideal oracle -/

/-- The forking adversary's oracles: its coins and a fresh-answer hash oracle. -/
inductive AdvIdx where
  | coin
  | hash
deriving DecidableEq, Repr

/-- Coins take no argument; hash queries take `k` words; every answer is one word. -/
def advSpec (k : ℕ) : OSpec AdvIdx :=
  ⟨fun o => match o with | .coin => 0 | .hash => k, fun _ => 1⟩

@[simp] theorem advSpec_cod (k : ℕ) (o : AdvIdx) : (advSpec k).cod o = 1 := rfl

@[simp] theorem advSpec_dom_coin (k : ℕ) : (advSpec k).dom .coin = 0 := rfl

@[simp] theorem advSpec_dom_hash (k : ℕ) : (advSpec k).dom .hash = k := rfl

/-- The adversary's ideal world: every coin and every hash answer fresh and uniform,
whatever the argument (stateless: the general forking lemma's answer sequence, not a random
oracle). -/
noncomputable def advIdeal : Impl AdvIdx Unit w :=
  fun _ _ _ => (uniformPMF w).map fun v => some ([v], ())

theorem uniformPMF_expect (f : Word w → ℝ≥0∞) :
    (uniformPMF w).expect f = ∑ v, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * f v := by
  rw [PMF.expect, tsum_fintype]
  simp [uniformPMF_apply]

theorem lossless_of_callExp {ρ : Type} {SJ : OSpec AdvIdx} {J : Impl AdvIdx ρ w}
    (h : ∀ o x st, x.length = SJ.dom o → J.callExp SJ o x st (fun _ _ => 1) = 1) :
    J.Lossless SJ := by
  intro o x st hx
  have := h o x st hx
  rw [Impl.callExp_eq_tsum] at this
  simpa only [mul_one] using this

theorem advIdeal_lossless (k : ℕ) : (advIdeal (w := w)).Lossless (advSpec k) :=
  lossless_of_callExp fun o x st _ => by
    rw [Impl.callExp_map (p := uniformPMF w) (A := fun v => [v]) (G := fun _ => ()) rfl]
    simp

/-! ## Call sites of the adversary -/

/-- A call site of the adversary writes one register of its own. -/
theorem callSite_single {nR nB k : ℕ} {o : AdvIdx} {dsts args : List Reg}
    (cs : CallSite (Footprint.above nR nB) (advSpec k) o dsts args) :
    ∃ d : ℕ, dsts = [d] ∧ d < nR := by
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp cs.2.1
  exact ⟨d, rfl, by simpa [Footprint.above] using cs.2.2.2.1 d (by simp)⟩

/-- Every run in the tape world has positive weight under the uniform tape. -/
theorem trace_uniform_ne_zero {C : CostModel} {c : Stmt TapeOp w} {s s' : State w}
    {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ} (he : Exec tapeSpec C c s τ s' t d p) :
    trace uniformImpl () τ () ≠ 0 := by
  classical
  have hall : ∀ q ∈ τ, q.ans.length = 1 := fun q hq => (he.query_arity q hq).2
  rw [trace_uniform, ite_eq_left_of_eq_true _ _ (eq_true hall)]
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))

/-! ## Word arithmetic for the cursors and fill indices -/

theorem toNat_one_of (hw : 1 < 2 ^ w) : (1 : BitVec w).toNat = 1 := by
  rw [show (1 : BitVec w) = BitVec.ofNat w 1 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

theorem one_ne_zero_of (hw : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := fun h => by
  have := congrArg BitVec.toNat h
  rw [toNat_one_of hw] at this
  simp at this

theorem toNat_add_one {x : BitVec w} (hw : 1 < 2 ^ w) (hx : x.toNat + 1 < 2 ^ w) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, toNat_one_of hw, Nat.mod_eq_of_lt hx]

theorem toNat_ofNat_of {n : ℕ} (h : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- A disequality of naturals, stated at `ℕ` so that `omega` can prove it for registers and
buffer names. -/
theorem natNe {a b : ℕ} (h : a ≠ b) : a ≠ b := h

/-- Overwriting position `n` and keeping the first `n + 1` entries appends the new entry to
the first `n`: one logged answer. -/
theorem take_set_succ {α : Type} (l : List α) {n : ℕ} (v : α) (h : n < l.length) :
    (l.set n v).take (n + 1) = l.take n ++ [v] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp [List.take_set_of_le]

/-! ## The logging handler (first run) -/

/-- The log buffer of each oracle. -/
def logBuf (nB : ℕ) : AdvIdx → BufId
  | .coin => nB
  | .hash => nB + 1

theorem logBuf_ne {nB : ℕ} {k k' : AdvIdx} (h : k' ≠ k) : logBuf nB k' ≠ logBuf nB k := by
  cases k <;> cases k' <;> simp_all [logBuf]

theorem logBuf_ge (nB : ℕ) (k : AdvIdx) : nB ≤ logBuf nB k := by
  cases k <;> simp [logBuf]

/-- The fill register of each oracle's log: the number of answers logged so far. -/
def fillReg (nR : ℕ) : AdvIdx → ℕ
  | .coin => nR + 3
  | .hash => nR + 5

theorem fillReg_ne {nR : ℕ} {k k' : AdvIdx} (h : k' ≠ k) : fillReg nR k' ≠ fillReg nR k := by
  cases k <;> cases k' <;> simp_all [fillReg]

theorem fillReg_cases (nR : ℕ) (k : AdvIdx) : fillReg nR k = nR + 3 ∨ fillReg nR k = nR + 5 := by
  cases k <;> simp [fillReg]

/-- **First run: log.** Each coin and each hash answer is a fresh tape word, stored into the
oracle's log at its fill index, which then advances. The store faults exactly when the log is
full (the fill index has reached the log's length `TA`). -/
def logH (nR nB : ℕ) : Handler TapeOp AdvIdx w := fun k dsts _ =>
  Stmt.rand (dsts.headD 0) ;; .memStore (logBuf nB k) (fillReg nR k) (dsts.headD 0) ;;
    .bin .add (fillReg nR k) (fillReg nR k) (nR + 2)

/-- The logs as the record's answer log: the first `fill` entries of each log buffer. -/
def logView (nR nB : ℕ) (s : State w) : AdvIdx → List (List (Word w)) :=
  fun k => ((s.bufs (logBuf nB k)).toList.take (s.regs (fillReg nR k)).toNat).map ([·])

theorem logView_setReg (nR nB : ℕ) (s : State w) {d : Reg} (hd : ∀ k, d ≠ fillReg nR k)
    (v : Word w) : logView nR nB (s.setReg d v) = logView nR nB s := by
  funext k
  simp [logView, regs_setReg_ne _ _ (hd k).symm]

theorem logView_setBuf (nR nB : ℕ) (s : State w) (k : AdvIdx) (a : Array (Word w)) :
    logView nR nB (s.setBuf (logBuf nB k) a) =
      Function.update (logView nR nB s) k
        ((a.toList.take (s.regs (fillReg nR k)).toNat).map ([·])) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp [logView]
  · rw [Function.update_of_ne h]
    simp only [logView, regs_setBuf]
    rw [bufs_setBuf_ne _ _ (logBuf_ne h)]

/-- Run 1's abstract oracle: fresh answers, logged per oracle, at most `TA` per oracle. -/
noncomputable abbrev logIdeal (TA : ℕ) : Impl AdvIdx (Unit × (AdvIdx → List (List (Word w)))) w :=
  (advIdeal (w := w)).record (fun _ => TA)

/-- Run 1's invariant: both logs of length `TA` with their fill indices within it, the
cursors zero, the constant one, and `A`'s start registers `s₀` saved. `logH` writes none of
the last four, but they must be in the invariant: the rewind reads them. -/
def logInv (nR nB TA : ℕ) (s₀ s : State w) : Prop :=
  (∀ k, (s.bufs (logBuf nB k)).size = TA ∧ (s.regs (fillReg nR k)).toNat ≤ TA) ∧
    s.regs nR = 0 ∧ s.regs (nR + 1) = 0 ∧ s.regs (nR + 2) = 1 ∧
    ∀ i < nR, s.regs (nR + 7 + i) = s₀.regs i

/-- A store: it terminates exactly when the index is within the buffer's length. -/
theorem wp_memStore {ι σ : Type} {S : OSpec ι} {I : Impl ι σ w} {C : CostModel} (b : BufId)
    (i src : Reg) (s : State w) (σ₀ : σ) (f : Outcome w → σ → ℝ≥0∞) :
    wp S I C (.memStore b i src) s σ₀ f =
      if h : (s.regs i).toNat < (s.bufs b).size then
        f (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) h), C.memStore, 0, 0) σ₀
      else 0 := by
  split
  · rename_i h
    exact wp_of_exec_nil (r := (_, C.memStore, 0, 0)) (.memStore h) f
  · rename_i h
    refine wpT_eq_zero_of_not_exec (fun τ s' t d p he => ?_) _
    cases he with
    | memStore h' => exact h h'

/-- The store and the increment of one logged answer: the log gains the destination word,
the fill index advances, nothing else of the adversary's region changes. -/
theorem logH_tail (C : CostModel) (nR nB : ℕ) (o : AdvIdx) {d : ℕ} (hd : d < nR)
    (s : State w) (h2 : s.regs (nR + 2) = 1) (hw : (s.regs (fillReg nR o)).toNat + 1 < 2 ^ w)
    (hlt : (s.regs (fillReg nR o)).toNat < (s.bufs (logBuf nB o)).size) :
    ∃ s' t dd pp, Exec tapeSpec C (.memStore (logBuf nB o) (fillReg nR o) d ;;
        .bin .add (fillReg nR o) (fillReg nR o) (nR + 2)) s [] s' t dd pp ∧
      s'.regs d = s.regs d ∧
      logView nR nB s' =
        Function.update (logView nR nB s) o (logView nR nB s o ++ [[s.regs d]]) := by
  have hf := fillReg_cases nR o
  have hdf : d ≠ fillReg nR o := by omega
  have hw1 : 1 < 2 ^ w := by omega
  refine ⟨_, _, _, _, Exec.seq_nil (Exec.memStore hlt) Exec.bin, by simp [hdf], ?_⟩
  funext k'
  by_cases hk : k' = o
  · subst hk
    simp only [logView, Function.update_self, regs_setReg_self, regs_setBuf, h2, BinOp.eval,
      toNat_add_one hw1 hw, bufs_setReg, bufs_setBuf_self, Array.toList_set]
    rw [take_set_succ _ _ (by simpa using hlt)]
    simp
  · have hf' := fillReg_ne (nR := nR) hk
    rw [Function.update_of_ne hk]
    simp only [logView, regs_setReg_ne _ _ hf', regs_setBuf,
      bufs_setReg, bufs_setBuf_ne _ _ (logBuf_ne hk)]

/-- **The per-call equation of `logH`.** -/
theorem logH_dist {C : CostModel} {nR nB TA k : ℕ} (hTA : TA < 2 ^ w) {s₀ : State w}
    {o : AdvIdx} {dsts args : List Reg}
    (cs : CallSite (Footprint.above nR nB) (advSpec k) o dsts args)
    {s : State w} (hs : logInv nR nB TA s₀ s)
    (φ : List (Word w) → Unit × (AdvIdx → List (List (Word w))) → ℝ≥0∞) :
    wp tapeSpec uniformImpl C (logH nR nB o dsts args) s ()
        (fun r σ' => φ (dsts.map r.1.regs) ((fun s _ => ((), logView nR nB s)) r.1 σ')) =
      (logIdeal TA).callExp (advSpec k) o (args.map s.regs) ((), logView nR nB s) φ := by
  classical
  obtain ⟨d, rfl, hd⟩ := callSite_single cs
  obtain ⟨hsz, hfl⟩ := hs.1 o
  have h2 : s.regs (nR + 2) = 1 := hs.2.2.2.1
  have hf := fillReg_cases nR o
  have hdf : fillReg nR o ≠ d := by omega
  have hd2 : nR + 2 ≠ d := by omega
  have hlen : (logView nR nB s o).length = (s.regs (fillReg nR o)).toNat := by
    simp only [logView, List.length_map, List.length_take, Array.length_toList, hsz]; omega
  simp only [logH, List.headD_cons]
  rw [wp_seq, wp_rand]
  by_cases hlt : (s.regs (fillReg nR o)).toNat < TA
  · have hJ : logIdeal (w := w) TA o (args.map s.regs) ((), logView nR nB s) =
        (uniformPMF w).map fun v =>
          some ([v], ((), Function.update (logView nR nB s) o (logView nR nB s o ++ [[v]]))) := by
      simp only [logIdeal, Impl.record, hlen, hlt, ↓reduceIte, advIdeal, PMF.map_comp]
      rfl
    rw [Impl.callExp_map hJ, uniformPMF_expect]
    simp only [List.length_singleton, advSpec_cod, ind_true, one_mul]
    congr 1; funext v
    obtain ⟨s', t', d', p', he, hreg, hview⟩ := logH_tail C nR nB o hd (s.setReg d v)
      (by rw [regs_setReg_ne _ _ hd2, h2])
      (by rw [regs_setReg_ne _ _ hdf]; omega)
      (by rw [regs_setReg_ne _ _ hdf, bufs_setReg, hsz]; exact hlt)
    rw [wp_of_exec_nil (r := (s', t', d', p')) he]
    have hdk : ∀ k, d ≠ fillReg nR k := fun k => by have := fillReg_cases nR k; omega
    simp only [seqOut, List.map_cons, List.map_nil, hreg, hview, regs_setReg_self,
      logView_setReg nR nB s hdk]
  · have hJ : logIdeal (w := w) TA o (args.map s.regs) ((), logView nR nB s) = PMF.pure none := by
      simp only [logIdeal, Impl.record, hlen, hlt, ↓reduceIte]
    rw [Impl.callExp_none hJ]
    simp [wp_seq, wp_memStore, regs_setReg_ne _ _ hdf, hsz, hlt]

/-- `logH` is safe from every state: per call one draw, one store and one increment,
memory-neutral. -/
theorem logH_safe (C : CostModel) (nR nB k : ℕ) :
    HandlerSafe tapeSpec C (advSpec k) (logH (w := w) nR nB) (Footprint.above nR nB)
      (fun _ => True) (1 + C.memStore + C.bin .add) 0 where
  inv_local _ _ _ _ := trivial
  writes o dsts args cs r hr hw := by
    obtain ⟨d, rfl, -⟩ := callSite_single cs
    simp only [Footprint.above, not_le] at hr
    have := fillReg_cases nR o
    simp only [logH, List.headD_cons, Writes_seq, Stmt.Writes, List.mem_singleton] at hw
    rcases hw with h | h | h
    · subst h; simp
    · exact h.elim
    · subst h; omega
  touches o dsts args _ b ht := by
    simp only [logH, Touches_seq, Stmt.Touches, false_or, or_false] at ht
    subst ht; exact logBuf_ge nB o
  safe o dsts args _ s τ s' t d p _ he := by
    obtain ⟨hd, hp⟩ := he.net_eq_zero_of_resizeFree (c := logH nR nB o dsts args)
      ⟨trivial, trivial, trivial⟩
    have := he.time_le_staticTime_of_loopFree (c := logH nR nB o dsts args)
      ⟨trivial, trivial, trivial⟩
    exact ⟨trivial, by simpa [logH, Stmt.staticTime, add_assoc] using this, hd, hp.le⟩

/-- One call of `logH`: the store was in bounds and the fill register advanced by the
constant in `nR + 2`. -/
theorem logH_fill {C : CostModel} {nR nB : ℕ} {o : AdvIdx} {d : ℕ} {args : List Reg}
    (hd : d < nR) {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ} {dd pp : ℤ}
    (he : Exec tapeSpec C (logH nR nB o [d] args) s τ s' t dd pp) :
    (s.regs (fillReg nR o)).toNat < (s.bufs (logBuf nB o)).size ∧
      s'.regs (fillReg nR o) = s.regs (fillReg nR o) + s.regs (nR + 2) := by
  have hf := fillReg_cases nR o
  simp only [logH, List.headD_cons] at he
  cases he with
  | seq e₁ e₂ =>
    cases e₂ with
    | seq e₃ e₄ =>
      cases e₃ with
      | memStore h =>
        cases e₄
        have hfr : ∀ r, r ≠ d → _ := fun r (hr : r ≠ d) =>
          e₁.frame_reg (r := r) (by simpa [Stmt.Writes] using hr)
        have hb := e₁.frame_buf (b := logBuf nB o) (by simp [Stmt.Touches])
        rw [hfr _ (by omega), hb] at h
        refine ⟨h, ?_⟩
        simp only [regs_setReg_self, regs_setBuf, BinOp.eval]
        rw [hfr _ (by omega), hfr _ (by omega)]

/-- The step of run 1's ghost: the oracle's log had room, and the answer was appended. -/
def logStep (TA : ℕ) (st : Unit × (AdvIdx → List (List (Word w)))) (q : Query AdvIdx w)
    (st' : Unit × (AdvIdx → List (List (Word w)))) : Prop :=
  (st.2 q.o).length < TA ∧ st'.2 = Function.update st.2 q.o (st.2 q.o ++ [q.ans])

theorem logView_local (nR nB : ℕ) (s s' : State w)
    (h : (Footprint.above nR nB).AgreeOn s s') : logView nR nB s = logView nR nB s' := by
  funext k
  have := fillReg_cases nR k
  simp only [logView, h.2 _ (logBuf_ge nB k),
    h.1 (fillReg nR k) (by simp only [Footprint.above]; omega)]

/-- `logH` moves its log view along the record's support. -/
theorem logH_tracks (C : CostModel) (nR nB TA k : ℕ) (hTA : TA < 2 ^ w) (s₀ : State w) :
    HandlerTracks tapeSpec C (advSpec k) (logH nR nB) (Footprint.above nR nB)
      (logInv nR nB TA s₀) (fun s => ((), logView nR nB s)) (logStep TA) :=
  HandlerTracks.of_dist (J := logIdeal TA) (α := fun s _ => ((), logView nR nB s))
    (fun s s' h => by rw [logView_local nR nB s s' h])
    (fun _ _ _ cs _ hs φ => logH_dist hTA cs hs φ) trace_uniform_ne_zero
    (fun k x ρ₀ a ρ' h _ => by
      obtain ⟨u, L⟩ := ρ₀
      obtain ⟨u', L'⟩ := ρ'
      rw [logIdeal, Impl.record_apply_some] at h
      by_contra hn
      exact h (by rw [ind_false fun hc => hn ⟨hc.1, hc.2⟩, zero_mul]))

theorem logInv_local (nR nB TA : ℕ) (s₀ s s' : State w)
    (h : (Footprint.above nR nB).AgreeOn s s') (hs : logInv nR nB TA s₀ s) :
    logInv nR nB TA s₀ s' := by
  obtain ⟨hr, hb⟩ := h
  obtain ⟨hl, h0, h1, h2, hsv⟩ := hs
  have hR : ∀ r, nR ≤ r → s'.regs r = s.regs r := fun r h => (hr r h).symm
  refine ⟨fun k => ?_, by rw [hR _ le_rfl, h0], by rw [hR _ (by omega), h1],
    by rw [hR _ (by omega), h2], fun i hi => by rw [hR _ (by omega), hsv i hi]⟩
  have := fillReg_cases nR k
  rw [← hb _ (logBuf_ge nB k), hR _ (by omega)]
  exact hl k

/-- **`logH` implements the logged ideal oracle** through the log view, from run 1's
invariant: per call at most `1 + C.memStore + C.bin .add`, no memory. -/
theorem logH_implements (C : CostModel) (nR nB TA k : ℕ) (hTA : TA < 2 ^ w) (s₀ : State w) :
    Implements tapeSpec uniformImpl C (advSpec k) (logIdeal TA) (logH nR nB)
      (Footprint.above nR nB) (fun s _ => ((), logView nR nB s)) (logInv nR nB TA s₀)
      (1 + C.memStore + C.bin .add) 0 where
  toHandlerSafe := (logH_safe C nR nB k).withInv (logInv_local nR nB TA s₀)
    (fun o dsts args cs s τ s' t d p hs he => by
      obtain ⟨d', rfl, hd'⟩ := callSite_single cs
      have hsize := he.size_eq_of_resizeFree (c := logH nR nB o [d'] args)
        ⟨trivial, trivial, trivial⟩
      have hW : ∀ r : ℕ, nR ≤ r → r ≠ fillReg nR o → s'.regs r = s.regs r := fun r hr hrf =>
        he.frame_reg fun hw => by
          simp only [logH, List.headD_cons, Writes_seq, Stmt.Writes, List.mem_singleton] at hw
          rcases hw with h | h | h
          · subst h; omega
          · exact h
          · exact hrf h
      have hf := fillReg_cases nR o
      obtain ⟨hlt, hfill⟩ := logH_fill hd' he
      obtain ⟨hl, h0, h1, h2, hsv⟩ := hs
      refine ⟨fun k' => ⟨by rw [hsize]; exact (hl k').1, ?_⟩, by rw [hW _ le_rfl (by omega), h0],
        by rw [hW _ (by omega) (by omega), h1], by rw [hW _ (by omega) (by omega), h2],
        fun i hi => by rw [hW _ (by omega) (by omega), hsv i hi]⟩
      by_cases hk' : k' = o
      · subst hk'
        rw [(hl k').1] at hlt
        have hw1 : 1 < 2 ^ w := by omega
        rw [hfill, h2, toNat_add_one hw1 (by omega)]
        omega
      · have := fillReg_cases nR k'
        rw [hW _ (by omega) (fillReg_ne hk')]
        exact (hl k').2)
  α_local _ s s' h := by rw [logView_local nR nB s s' h]
  dist _ _ _ cs _ _ hs φ := logH_dist hTA cs hs φ

/-! ## The replaying handler (second run) -/

/-- **Second run: replay.** Coins come from the coin log while it lasts (cursor below the
coin fill, register `nR + 3`), then fresh. Hash answer `i` comes from the hash log while
`i + 1 <` the hash fill (register `nR + 5`), so the last logged hash query (the fork point)
and every later hash query are answered freshly. Both cursors advance only when replaying,
so they never pass the fills and never wrap. -/
def replayH (nR nB : ℕ) : Handler TapeOp AdvIdx w
  | .coin, dsts, _ =>
    .bin .ult (nR + 4) nR (nR + 3) ;;
      .ifNZ (nR + 4) (.memLoad (dsts.headD 0) nB nR ;; .bin .add nR nR (nR + 2))
        (Stmt.rand (dsts.headD 0))
  | .hash, dsts, _ =>
    .bin .add (nR + 4) (nR + 1) (nR + 2) ;; .bin .ult (nR + 4) (nR + 4) (nR + 5) ;;
      .ifNZ (nR + 4) (.memLoad (dsts.headD 0) (nB + 1) (nR + 1) ;; .bin .add (nR + 1) (nR + 1) (nR + 2))
        (Stmt.rand (dsts.headD 0))

/-- Run 2's abstract state: the logged coins and hash answers, and the two cursors. -/
structure ReplaySt (w : ℕ) where
  coins : List (Word w)
  answers : List (Word w)
  iC : ℕ
  iH : ℕ

/-- **The rewound adversary's oracle**, the Lean mirror of `replayH`: coins from the log
while it lasts, then fresh; hash answer `i` from the log while `i + 1 <` its length, then
fresh. -/
noncomputable def replayImpl : Impl AdvIdx (ReplaySt w) w
  | .coin, _, st =>
    if st.iC < st.coins.length then
      PMF.pure (some ([st.coins.getD st.iC 0], { st with iC := st.iC + 1 }))
    else (uniformPMF w).map fun v => some ([v], st)
  | .hash, _, st =>
    if st.iH + 1 < st.answers.length then
      PMF.pure (some ([st.answers.getD st.iH 0], { st with iH := st.iH + 1 }))
    else (uniformPMF w).map fun v => some ([v], st)

theorem replayImpl_lossless (k : ℕ) : (replayImpl (w := w)).Lossless (advSpec k) :=
  lossless_of_callExp fun o x st _ => by
    cases o
    · by_cases h : st.iC < st.coins.length
      · rw [Impl.callExp_some (a := [st.coins.getD st.iC 0]) (ρ' := { st with iC := st.iC + 1 })
          (by simp only [replayImpl, h, ↓reduceIte]) rfl]
      · rw [Impl.callExp_map (p := uniformPMF w) (A := fun v => [v]) (G := fun _ => st)
          (by simp [replayImpl, h])]
        simp
    · by_cases h : st.iH + 1 < st.answers.length
      · rw [Impl.callExp_some (a := [st.answers.getD st.iH 0]) (ρ' := { st with iH := st.iH + 1 })
          (by simp only [replayImpl, h, ↓reduceIte]) rfl]
      · rw [Impl.callExp_map (p := uniformPMF w) (A := fun v => [v]) (G := fun _ => st)
          (by simp [replayImpl, h])]
        simp

/-- The view of the replay state in the extractor's buffers, fill registers and cursor
registers: the logs are the first `fill` entries of the log buffers. -/
def replayView (nR nB : ℕ) (s : State w) : ReplaySt w :=
  ⟨(s.bufs nB).toList.take (s.regs (nR + 3)).toNat,
    (s.bufs (nB + 1)).toList.take (s.regs (nR + 5)).toNat, (s.regs nR).toNat,
    (s.regs (nR + 1)).toNat⟩

/-- Run 2's invariant: the constant one, fills of at most `TA` within the log buffers,
cursors within the fills. -/
def replayInv (nR nB TA : ℕ) (s : State w) : Prop :=
  s.regs (nR + 2) = 1 ∧ (s.regs (nR + 3)).toNat ≤ TA ∧ (s.regs (nR + 5)).toNat ≤ TA ∧
    (s.regs (nR + 3)).toNat ≤ (s.bufs nB).size ∧
    (s.regs (nR + 5)).toNat ≤ (s.bufs (nB + 1)).size ∧
    (s.regs nR).toNat ≤ (s.regs (nR + 3)).toNat ∧ (s.regs (nR + 1)).toNat ≤ (s.regs (nR + 5)).toNat


theorem replayH_dist {C : CostModel} {nR nB TA k : ℕ} (hTA : TA + 1 < 2 ^ w) {o : AdvIdx}
    {dsts args : List Reg} (cs : CallSite (Footprint.above nR nB) (advSpec k) o dsts args)
    {s : State w} (hs : replayInv nR nB TA s) (φ : List (Word w) → ReplaySt w → ℝ≥0∞) :
    wp tapeSpec uniformImpl C (replayH nR nB o dsts args) s ()
        (fun r σ' => φ (dsts.map r.1.regs) ((fun s _ => replayView nR nB s) r.1 σ')) =
      replayImpl.callExp (advSpec k) o (args.map s.regs) (replayView nR nB s) φ := by
  classical
  obtain ⟨d, rfl, hd⟩ := callSite_single cs
  obtain ⟨h2, hfC, hfH, hbC, hbH, hiC, hiH⟩ := hs
  have hw1 : 1 < 2 ^ w := by omega
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw1
  have hd0 : d ≠ nR := by omega
  have hd1 : d ≠ nR + 1 := by omega
  have hd2 : d ≠ nR + 2 := by omega
  have hd3 : d ≠ nR + 3 := by omega
  have hd4 : d ≠ nR + 4 := by omega
  have hd5 : d ≠ nR + 5 := by omega
  have he0 : nR ≠ d := by omega
  have he1 : nR + 1 ≠ d := by omega
  have he2 : nR + 2 ≠ d := by omega
  have he3 : nR + 3 ≠ d := by omega
  have he5 : nR + 5 ≠ d := by omega
  have hmC : min (s.regs (nR + 3)).toNat (s.bufs nB).size = (s.regs (nR + 3)).toNat := by omega
  have hmH : min (s.regs (nR + 5)).toNat (s.bufs (nB + 1)).size = (s.regs (nR + 5)).toNat := by
    omega
  let G : State w → Unit → ℝ≥0∞ := fun s' _ => φ [s'.regs d] (replayView nR nB s')
  change wp tapeSpec uniformImpl C _ s () (fun r σ' => G r.1 σ') = _
  cases o
  · -- coin
    simp only [replayH, List.headD_cons]
    by_cases hlt : (s.regs nR).toNat < (s.regs (nR + 3)).toNat
    · have he := (Exec.seq_nil Exec.bin (Exec.ifNZ_true (by simp [BinOp.eval, hlt, hw0])
        (Exec.seq_nil (Exec.memLoad (by simp; omega)) Exec.bin)) :
          Exec tapeSpec C (.bin .ult (nR + 4) nR (nR + 3) ;;
            .ifNZ (nR + 4) (.memLoad d nB nR ;; .bin .add nR nR (nR + 2)) (Stmt.rand d)) s []
            _ _ _ _)
      rw [wp_of_exec_nil (r := (_, _, _, _)) he]
      have hJ : replayImpl (w := w) .coin (args.map s.regs) (replayView nR nB s) =
          PMF.pure (some ([((s.bufs nB).toList.take (s.regs (nR + 3)).toNat).getD
              (s.regs nR).toNat 0],
            { replayView nR nB s with iC := (s.regs nR).toNat + 1 })) := by
        simp [replayImpl, replayView, hmC, hlt]
      rw [Impl.callExp_some hJ (by simp)]
      have hiC1 : (s.regs nR).toNat + 1 < 2 ^ w := by omega
      have hltC : (s.regs nR).toNat < (s.bufs nB).size := by omega
      simp [G, replayView, hd0, he0, he1, he2, he3, he5, hlt, h2, Nat.mod_eq_of_lt hiC1,
        List.getD_eq_getElem?_getD, getElem?_pos, hltC]
    · rw [wp_seq_of_exec_nil Exec.bin () G,
        wp_ifNZ_false (by simp [BinOp.eval, hlt]), wp_rand]
      have hJ : replayImpl (w := w) .coin (args.map s.regs) (replayView nR nB s) =
          (uniformPMF w).map fun v => some ([v], replayView nR nB s) := by
        simp [replayImpl, replayView, hmC, hlt]
      rw [Impl.callExp_map hJ, uniformPMF_expect]
      congr 1; funext v
      simp [G, replayView, he0, he1, he3, he5]
  · -- hash
    simp only [replayH, List.headD_cons]
    have hiH1 : (s.regs (nR + 1)).toNat + 1 < 2 ^ w := by omega
    by_cases hlt : (s.regs (nR + 1)).toNat + 1 < (s.regs (nR + 5)).toNat
    · have he := (Exec.seq_nil Exec.bin (Exec.seq_nil Exec.bin
        (Exec.ifNZ_true (by simp [BinOp.eval, h2, Nat.mod_eq_of_lt hiH1, hlt, hw0])
          (Exec.seq_nil (Exec.memLoad (by simp; omega)) Exec.bin))) :
          Exec tapeSpec C (.bin .add (nR + 4) (nR + 1) (nR + 2) ;;
            .bin .ult (nR + 4) (nR + 4) (nR + 5) ;;
            .ifNZ (nR + 4) (.memLoad d (nB + 1) (nR + 1) ;; .bin .add (nR + 1) (nR + 1) (nR + 2))
              (Stmt.rand d)) s [] _ _ _ _)
      rw [wp_of_exec_nil (r := (_, _, _, _)) he]
      have hJ : replayImpl (w := w) .hash (args.map s.regs) (replayView nR nB s) =
          PMF.pure (some ([((s.bufs (nB + 1)).toList.take (s.regs (nR + 5)).toNat).getD
              (s.regs (nR + 1)).toNat 0],
            { replayView nR nB s with iH := (s.regs (nR + 1)).toNat + 1 })) := by
        simp [replayImpl, replayView, hmH, hlt]
      rw [Impl.callExp_some hJ (by simp)]
      have hlt' : (s.regs (nR + 1)).toNat < (s.regs (nR + 5)).toNat := by omega
      have hltH : (s.regs (nR + 1)).toNat < (s.bufs (nB + 1)).size := by omega
      simp [G, replayView, hd1, he0, he1, he2, he3, he5, hlt, hlt', h2, Nat.mod_eq_of_lt hiH1,
        List.getD_eq_getElem?_getD, getElem?_pos, hltH]
    · rw [wp_seq_of_exec_nil Exec.bin () G, wp_seq_of_exec_nil Exec.bin () G,
        wp_ifNZ_false (by simp [BinOp.eval, h2, Nat.mod_eq_of_lt hiH1, hlt]), wp_rand]
      have hJ : replayImpl (w := w) .hash (args.map s.regs) (replayView nR nB s) =
          (uniformPMF w).map fun v => some ([v], replayView nR nB s) := by
        simp [replayImpl, replayView, hmH, hlt]
      rw [Impl.callExp_map hJ, uniformPMF_expect]
      congr 1; funext v
      simp [G, replayView, he0, he1, he3, he5]

/-- The per-call cost bound of the replaying handler. -/
def replayK (C : CostModel) : ℕ :=
  C.bin .add + C.bin .ult + C.branch + (C.memLoad + C.bin .add + 1)

/-- `replayH` is safe from every state: loop-free, memory-neutral, at most `replayK C`. -/
theorem replayH_safe (C : CostModel) (nR nB k : ℕ) :
    HandlerSafe tapeSpec C (advSpec k) (replayH (w := w) nR nB) (Footprint.above nR nB)
      (fun _ => True) (replayK C) 0 where
  inv_local _ _ _ _ := trivial
  writes o dsts args cs r hr hw := by
    obtain ⟨d, rfl, -⟩ := callSite_single cs
    simp only [Footprint.above, not_le] at hr
    have key : r = nR + 4 ∨ r = d ∨ r = nR ∨ r = nR + 1 := by
      cases o <;> simp [replayH, Stmt.Writes] at hw <;> tauto
    rcases key with h | h | h | h <;> subst h <;> first | exact absurd hr (by omega) | simp
  touches o dsts args _ b ht := by
    cases o <;> simp [replayH, Stmt.Touches] at ht
  safe o dsts args _ s τ s' t d p _ he := by
    have hlf : (replayH (w := w) nR nB o dsts args).LoopFree := by
      cases o <;> simp [replayH, Stmt.LoopFree]
    have hcf : (replayH (w := w) nR nB o dsts args).ResizeFree := by
      cases o <;> simp [replayH, Stmt.ResizeFree]
    obtain ⟨hd, hp⟩ := he.net_eq_zero_of_resizeFree hcf
    refine ⟨trivial, ?_, hd, hp.le⟩
    have := he.time_le_staticTime_of_loopFree hlf
    cases o <;> simp [replayH, Stmt.staticTime] at this <;> simp only [replayK] <;> omega

/-- The step of run 2's ghost: the support of `replayImpl`. -/
def replayStep (st : ReplaySt w) (q : Query AdvIdx w) (st' : ReplaySt w) : Prop :=
  match q.o with
  | .coin => if st.iC < st.coins.length then
      q.ans = [st.coins.getD st.iC 0] ∧ st' = { st with iC := st.iC + 1 } else st' = st
  | .hash => if st.iH + 1 < st.answers.length then
      q.ans = [st.answers.getD st.iH 0] ∧ st' = { st with iH := st.iH + 1 } else st' = st

theorem replayView_local (nR nB : ℕ) (s s' : State w)
    (h : (Footprint.above nR nB).AgreeOn s s') : replayView nR nB s = replayView nR nB s' := by
  obtain ⟨hr, hb⟩ := h
  simp only [replayView, hb nB le_rfl, hb (nB + 1) (by simp [Footprint.above]),
    hr nR le_rfl, hr (nR + 1) (by simp [Footprint.above]), hr (nR + 3) (by simp [Footprint.above]),
    hr (nR + 5) (by simp [Footprint.above])]

theorem replayImpl_support {o : AdvIdx} {x a : List (Word w)} {st st' : ReplaySt w}
    (h : replayImpl o x st (some (a, st')) ≠ 0) : replayStep st ⟨o, x, a⟩ st' := by
  classical
  cases o
  · by_cases hc : st.iC < st.coins.length
    · simp only [replayImpl, hc, ↓reduceIte, PMF.pure_apply, ne_eq, ite_eq_right_iff,
        Option.some.injEq, Prod.mk.injEq, one_ne_zero, imp_false, not_not] at h
      simp only [replayStep, hc, ↓reduceIte]
      exact h
    · simp only [replayImpl, hc, ↓reduceIte, uniformPMF_map_apply, ne_eq, ite_eq_right_iff,
        not_forall] at h
      simp only [replayStep, hc, ↓reduceIte]
      exact h.1.2
  · by_cases hc : st.iH + 1 < st.answers.length
    · simp only [replayImpl, hc, ↓reduceIte, PMF.pure_apply, ne_eq, ite_eq_right_iff,
        Option.some.injEq, Prod.mk.injEq, one_ne_zero, imp_false, not_not] at h
      simp only [replayStep, hc, ↓reduceIte]
      exact h
    · simp only [replayImpl, hc, ↓reduceIte, uniformPMF_map_apply, ne_eq, ite_eq_right_iff,
        not_forall] at h
      simp only [replayStep, hc, ↓reduceIte]
      exact h.1.2

/-- `replayH` moves its view along `replayImpl`'s support. -/
theorem replayH_tracks (C : CostModel) (nR nB TA k : ℕ) (hTA : TA + 1 < 2 ^ w) :
    HandlerTracks tapeSpec C (advSpec k) (replayH (w := w) nR nB) (Footprint.above nR nB)
      (replayInv nR nB TA) (fun s => replayView nR nB s) replayStep :=
  HandlerTracks.of_dist (J := replayImpl) (α := fun s _ => replayView nR nB s)
    (fun s s' h => replayView_local nR nB s s' h)
    (fun _ _ _ cs _ hs φ => replayH_dist hTA cs hs φ) trace_uniform_ne_zero
    (fun _ _ _ _ _ h _ => replayImpl_support h)

theorem replayInv_local (nR nB TA : ℕ) (s s' : State w)
    (h : (Footprint.above nR nB).AgreeOn s s') (hs : replayInv nR nB TA s) :
    replayInv nR nB TA s' := by
  obtain ⟨hr, hb⟩ := h
  have e0 := hr nR le_rfl
  have e1 := hr (nR + 1) (by simp [Footprint.above])
  have e2 := hr (nR + 2) (by simp [Footprint.above])
  have e3 := hr (nR + 3) (by simp [Footprint.above])
  have e5 := hr (nR + 5) (by simp [Footprint.above])
  have f0 := hb nB le_rfl
  have f1 := hb (nB + 1) (by simp [Footprint.above])
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := hs
  exact ⟨by rw [← e2, h2], by rw [← e3]; exact h3, by rw [← e5]; exact h4,
    by rw [← e3, ← f0]; exact h5, by rw [← e5, ← f1]; exact h6, by rw [← e0, ← e3]; exact h7,
    by rw [← e1, ← e5]; exact h8⟩

/-- `replayH` keeps run 2's invariant. -/
theorem replayH_keeps (C : CostModel) (nR nB TA k : ℕ) (hTA : TA + 1 < 2 ^ w) {o : AdvIdx}
    {dsts args : List Reg} (cs : CallSite (Footprint.above nR nB) (advSpec k) o dsts args)
    {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ} (hs : replayInv nR nB TA s)
    (he : Exec tapeSpec C (replayH nR nB o dsts args) s τ s' t d p) : replayInv nR nB TA s' := by
  have hst := (replayH_tracks C nR nB TA k hTA).2 o dsts args cs s τ s' t d p hs he
  have hnt : ∀ b, ¬ (replayH (w := w) nR nB o dsts args).Touches b := fun b ht =>
    by cases o <;> simp [replayH, Stmt.Touches] at ht
  have f0 := he.frame_buf (hnt nB)
  have f1 := he.frame_buf (hnt (nB + 1))
  obtain ⟨d', rfl, hd'⟩ := callSite_single cs
  have hne2 : nR + 2 ≠ d' := by omega
  have hne3 : nR + 3 ≠ d' := by omega
  have hne5 : nR + 5 ≠ d' := by omega
  have e2 : s'.regs (nR + 2) = s.regs (nR + 2) := he.frame_reg fun hw => by
    cases o <;> simp [replayH, Stmt.Writes, hne2] at hw
  have e3 : s'.regs (nR + 3) = s.regs (nR + 3) := he.frame_reg fun hw => by
    cases o <;> simp [replayH, Stmt.Writes, hne3] at hw
  have e5 : s'.regs (nR + 5) = s.regs (nR + 5) := he.frame_reg fun hw => by
    cases o <;> simp [replayH, Stmt.Writes, hne5] at hw
  obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := hs
  have hcur : (s'.regs nR).toNat ≤ (s.regs (nR + 3)).toNat ∧
      (s'.regs (nR + 1)).toNat ≤ (s.regs (nR + 5)).toNat := by
    cases o <;> simp only [replayStep] at hst <;> split_ifs at hst with hc
    all_goals first
      | (have hC := congrArg ReplaySt.iC hst.2
         have hH := congrArg ReplaySt.iH hst.2
         simp only [replayView, List.length_take, Array.length_toList] at hC hH hc
         omega)
      | (have hC := congrArg ReplaySt.iC hst
         have hH := congrArg ReplaySt.iH hst
         simp only [replayView] at hC hH
         omega)
  exact ⟨by rw [e2, h2], by rw [e3]; exact h3, by rw [e5]; exact h4, by rw [e3, f0]; exact h5,
    by rw [e5, f1]; exact h6, by rw [e3]; exact hcur.1, by rw [e5]; exact hcur.2⟩

/-- **`replayH` implements `replayImpl`** through the view of the logs and cursors, from
run 2's invariant: per call at most `replayK C`, no memory. -/
theorem replayH_implements (C : CostModel) (nR nB TA k : ℕ) (hTA : TA + 1 < 2 ^ w) :
    Implements tapeSpec uniformImpl C (advSpec k) replayImpl (replayH (w := w) nR nB)
      (Footprint.above nR nB) (fun s _ => replayView nR nB s) (replayInv nR nB TA)
      (replayK C) 0 where
  toHandlerSafe := (replayH_safe C nR nB k).withInv (replayInv_local nR nB TA)
    (fun _ _ _ cs _ _ _ _ _ _ hs he => replayH_keeps C nR nB TA k hTA cs hs he)
  α_local _ s s' h := replayView_local nR nB s s' h
  dist _ _ _ cs _ _ hs φ := replayH_dist hTA cs hs φ


/-! ## The extractor -/

/-- Copy registers `src + i` into `dst + i`, for `i < n`. -/
def copyRegs (dst src : ℕ) : ℕ → Stmt TapeOp w
  | 0 => .skip
  | n + 1 => copyRegs dst src n ;; .mov (dst + n) (src + n)

/-- Free buffers `0, …, n - 1` (resize each to length 0). -/
def freeBufs : ℕ → Stmt TapeOp w
  | 0 => .skip
  | n + 1 => freeBufs n ;; .memResizeI n 0

/-- Setup: resize both logs to length `TA` (a run of time `TA` makes at most `TA` calls),
zero the cursors and the fill registers, set the constant, save the adversary's
registers. -/
def setupF (nR nB TA : ℕ) : Stmt TapeOp w :=
  .memResizeI nB (BitVec.ofNat w TA) ;; .memResizeI (nB + 1) (BitVec.ofNat w TA) ;;
    .imm nR 0 ;; .imm (nR + 1) 0 ;; .imm (nR + 2) 1 ;; .imm (nR + 3) 0 ;; .imm (nR + 5) 0 ;;
    copyRegs (nR + 7) 0 nR

/-- The rewind: keep the first output (register `0`), restore the adversary's registers,
free its buffers. The logs and their fill registers are kept: the replay reads them. -/
def midF (nR nB : ℕ) : Stmt TapeOp w :=
  .mov (nR + 6) 0 ;; copyRegs 0 (nR + 7) nR ;; freeBufs nB

/-- **The forking extractor**, a Lean function of the adversary's code: run it with logged
coins and answers, rewind, run it again replaying the coins (by position, while the log lasts)
and every hash answer before the last one, answering the last hash query and every later hash
query freshly. -/
def forkE (nR nB TA : ℕ) (A : Stmt AdvIdx w) : Stmt TapeOp w :=
  setupF nR nB TA ;; A.subst (logH nR nB) ;; midF nR nB ;; A.subst (replayH nR nB)

/-- The extractor's worst-case time: setup, the logged run, the rewind, the replayed run. -/
def forkTime (C : CostModel) (nR nB TA : ℕ) : ℕ :=
  (setupF (w := w) nR nB TA).staticTime C + (1 + C.memStore + C.bin .add) * TA +
    (midF (w := w) nR nB).staticTime C + replayK C * TA

theorem copyRegs_loopFree (dst src n : ℕ) : (copyRegs (w := w) dst src n).LoopFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

theorem freeBufs_loopFree (n : ℕ) : (freeBufs (w := w) n).LoopFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

theorem copyRegs_queryFree (dst src n : ℕ) : (copyRegs (w := w) dst src n).QueryFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

theorem freeBufs_queryFree (n : ℕ) : (freeBufs (w := w) n).QueryFree := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

theorem copyRegs_exec (C : CostModel) (dst src n : ℕ) (hdis : src + n ≤ dst ∨ dst + n ≤ src)
    (s : State w) :
    ∃ s', Exec tapeSpec C (copyRegs dst src n) s [] s' (n * C.mov) 0 0 ∧ s'.bufs = s.bufs ∧
      (∀ i < n, s'.regs (dst + i) = s.regs (src + i)) ∧
      ∀ r : ℕ, (r < dst ∨ dst + n ≤ r) → s'.regs r = s.regs r := by
  induction n with
  | zero =>
    exact ⟨s, by rw [Nat.zero_mul]; exact .skip, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨s₁, e₁, hb, hcp, hfr⟩ := ih (by omega)
    refine ⟨s₁.setReg (dst + n) (s₁.regs (src + n)), ?_, by simp [hb], ?_, ?_⟩
    · have := Exec.seq_nil e₁ (Exec.mov (S := tapeSpec) (C := C) (d := dst + n) (a := src + n)
        (s := s₁))
      rw [show n * C.mov + C.mov = (n + 1) * C.mov by ring] at this
      exact (by simpa using this : Exec tapeSpec C (copyRegs dst src n ;; .mov (dst + n) (src + n))
        s [] _ ((n + 1) * C.mov) 0 0)
    · intro i hi
      by_cases hin : i = n
      · subst hin
        rw [regs_setReg_self, hfr (src + i) (by omega)]
      · rw [regs_setReg_ne _ _ (show dst + i ≠ dst + n by omega), hcp i (by omega)]
    · intro r hr
      rw [regs_setReg_ne _ _ (show r ≠ dst + n by omega), hfr r (by omega)]

theorem freeBufs_exec (C : CostModel) (n : ℕ) (s : State w) :
    ∃ s' d p, Exec tapeSpec C (freeBufs n) s [] s' (n * C.memResize) d p ∧ d ≤ 0 ∧ p ≤ 0 ∧
      s'.regs = s.regs ∧ (∀ b < n, s'.bufs b = #[]) ∧ ∀ b, n ≤ b → s'.bufs b = s.bufs b := by
  induction n with
  | zero =>
    exact ⟨s, 0, 0, by rw [Nat.zero_mul]; exact .skip, le_rfl, le_rfl, rfl,
      fun b hb => absurd hb (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨s₁, d₁, p₁, e₁, hd, hp, hr, hlo, hhi⟩ := ih
    have e := Exec.seq_nil e₁ (Exec.memResizeI (S := tapeSpec) (C := C) (b := n) (n := 0)
      (s := s₁))
    rw [show n * C.memResize + (C.memResize + (0 : Word w).toNat * C.allocPerWord) =
      (n + 1) * C.memResize by simp; ring] at e
    refine ⟨_, _, _, e, ?_, ?_, by simp [hr], fun b hb => ?_, fun b hb => ?_⟩
    · have h0 : ((0 : Word w).toNat : ℤ) = 0 := by simp
      rw [h0]; omega
    · have h0 : ((0 : Word w).toNat : ℤ) = 0 := by simp
      rw [h0]; omega
    · by_cases hbn : b = n
      · subst hbn; simp
      · rw [bufs_resizeBuf_ne _ _ hbn]; exact hlo b (by omega)
    · rw [bufs_resizeBuf_ne _ _ (show b ≠ n by omega)]
      exact hhi b (by omega)

/-- The state after setup: logs of length `TA` (when `TA` is a word) with empty views, fills
and cursors zero, the constant one, the adversary's registers saved, and the adversary's
region untouched. -/
theorem setupF_exec (C : CostModel) (nR nB TA : ℕ) (s : State w) :
    ∃ s₁ t d p, Exec tapeSpec C (setupF nR nB TA) s [] s₁ t d p ∧ d ≤ 2 * TA ∧ p ≤ 2 * TA ∧
      (TA < 2 ^ w → logInv nR nB TA s s₁) ∧ (∀ i < nR, s₁.regs (nR + 7 + i) = s.regs i) ∧
      logView nR nB s₁ = (fun _ => []) ∧ (Footprint.above nR nB).AgreeOff s₁ s := by
  have hTA' : (BitVec.ofNat w TA).toNat ≤ TA := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  let s₀ : State w :=
    ((((((s.resizeBuf nB (BitVec.ofNat w TA).toNat).resizeBuf (nB + 1)
      (BitVec.ofNat w TA).toNat).setReg nR 0).setReg (nR + 1) 0).setReg (nR + 2) 1).setReg
      (nR + 3) 0).setReg (nR + 5) 0
  obtain ⟨s₁, e₁, hb, hcp, hfr⟩ := copyRegs_exec C (nR + 7) 0 nR (by omega) s₀
  have e := Exec.seq_nil (Exec.memResizeI (S := tapeSpec) (C := C) (b := nB)
      (n := BitVec.ofNat w TA) (s := s))
    (Exec.seq_nil Exec.memResizeI (Exec.seq_nil Exec.imm (Exec.seq_nil Exec.imm
      (Exec.seq_nil Exec.imm (Exec.seq_nil Exec.imm (Exec.seq_nil Exec.imm e₁))))))
  have hsv : ∀ i < nR, s₁.regs (nR + 7 + i) = s.regs i := fun i hi => by
    rw [hcp i hi]
    simp [s₀, natNe (a := i) (b := nR + 5) (by omega), natNe (a := i) (b := nR + 3) (by omega),
      natNe (a := i) (b := nR + 2) (by omega), natNe (a := i) (b := nR + 1) (by omega),
      natNe (a := i) (b := nR) (by omega)]
  have h3 := hfr (nR + 3) (by omega)
  have h5 := hfr (nR + 5) (by omega)
  refine ⟨s₁, _, _, _, e, ?_, ?_, fun hTA => ⟨fun k => ?_, ?_, ?_, ?_, hsv⟩, hsv, ?_, ?_⟩
  · simp only [bufs_resizeBuf_ne _ _ (show nB + 1 ≠ nB by omega)]; omega
  · simp only [bufs_resizeBuf_ne _ _ (show nB + 1 ≠ nB by omega)]; omega
  · cases k <;> simp [logBuf, fillReg, hb, h3, h5, s₀, toNat_ofNat_of hTA]
  · rw [hfr nR (by omega)]; simp [s₀]
  · rw [hfr (nR + 1) (by omega)]; simp [s₀]
  · rw [hfr (nR + 2) (by omega)]; simp [s₀]
  · funext k; cases k <;> simp [logView, logBuf, fillReg, h3, h5, s₀]
  · refine ⟨fun r hr => ?_, fun b hb' => ?_⟩
    · simp only [Footprint.above, not_le] at hr
      rw [hfr r (by omega)]
      simp [s₀, natNe (a := r) (b := nR + 5) (by omega), natNe (a := r) (b := nR + 3) (by omega),
        natNe (a := r) (b := nR + 2) (by omega), natNe (a := r) (b := nR + 1) (by omega),
        natNe (a := r) (b := nR) (by omega)]
    · simp only [Footprint.above, not_le] at hb'
      simp [hb, s₀, natNe (a := b) (b := nB) (by omega),
        natNe (a := b) (b := nB + 1) (by omega)]

/-- The rewind from the saved registers alone: the adversary's region restored to `s₀`'s
(its registers from the saved copies, its buffers freed), the first output saved, and the
rest of the extractor's region (logs, fills, cursors, the constant) untouched. -/
theorem midF_exec' (C : CostModel) {nR nB : ℕ} {s₀ s : State w}
    (hsv : ∀ i < nR, s.regs (nR + 7 + i) = s₀.regs i) (hs₀ : ∀ b < nB, s₀.bufs b = #[]) :
    ∃ s₂ t d p, Exec tapeSpec C (midF nR nB) s [] s₂ t d p ∧ d ≤ 0 ∧ p ≤ 0 ∧
      (Footprint.above nR nB).AgreeOff s₂ s₀ ∧ s₂.regs (nR + 6) = s.regs 0 ∧
      (∀ r : ℕ, nR ≤ r → r ≠ nR + 6 → s₂.regs r = s.regs r) ∧
      ∀ b : ℕ, nB ≤ b → s₂.bufs b = s.bufs b := by
  let sa : State w := s.setReg (nR + 6) (s.regs 0)
  obtain ⟨sb, eb, hbb, hbcp, hbfr⟩ := copyRegs_exec C 0 (nR + 7) nR (by omega) sa
  obtain ⟨s₂, d₂, p₂, e₂, hd, hp, hr, hlo, hhi⟩ := freeBufs_exec C nB sb
  have e := Exec.seq_nil (Exec.mov (S := tapeSpec) (C := C) (d := nR + 6) (a := 0) (s := s))
    (Exec.seq_nil eb e₂)
  have hR : ∀ r : ℕ, nR ≤ r → s₂.regs r = sa.regs r := fun r h => by
    rw [hr, hbfr r (by omega)]
  refine ⟨s₂, _, _, _, e, by omega, by omega, ⟨fun r hr' => ?_, fun b hb => ?_⟩, ?_,
    fun r hr hr6 => ?_, fun b hb => ?_⟩
  · simp only [Footprint.above, not_le] at hr'
    have hcp := hbcp r hr'
    rw [Nat.zero_add] at hcp
    rw [hr, hcp]
    simp [sa, show nR + 7 + r ≠ nR + 6 by omega, hsv r hr']
  · simp only [Footprint.above, not_le] at hb
    rw [hlo b hb, hs₀ b hb]
  · rw [hR _ (by omega)]; simp [sa]
  · rw [hR _ hr]; simp [sa, hr6]
  · rw [hhi _ hb, hbb]; rfl

/-- The state after the rewind: the adversary's region restored to `s₀`'s (its registers
from the saved copies, its buffers freed), the first output saved, the cursors at zero, the
logs and fills kept. -/
theorem midF_exec (C : CostModel) {nR nB TA : ℕ} {s₀ s : State w}
    (hs : logInv nR nB TA s₀ s) (hs₀ : ∀ b < nB, s₀.bufs b = #[]) :
    ∃ s₂ t d p, Exec tapeSpec C (midF nR nB) s [] s₂ t d p ∧ d ≤ 0 ∧ p ≤ 0 ∧
      (Footprint.above nR nB).AgreeOff s₂ s₀ ∧ replayInv nR nB TA s₂ ∧
      s₂.regs (nR + 6) = s.regs 0 ∧
      replayView nR nB s₂ = ⟨(s.bufs nB).toList.take (s.regs (nR + 3)).toNat,
        (s.bufs (nB + 1)).toList.take (s.regs (nR + 5)).toNat, 0, 0⟩ := by
  obtain ⟨hl, h0, h1, h2, hsv⟩ := hs
  obtain ⟨s₂, t, d, p, e, hd, hp, hag, hout, hR, hB⟩ := midF_exec' C hsv hs₀
  have hC := hl .coin
  have hH := hl .hash
  simp only [logBuf, fillReg] at hC hH
  refine ⟨s₂, t, d, p, e, hd, hp, hag, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hout, ?_⟩
  · rw [hR _ (by omega) (by omega), h2]
  · rw [hR _ (by omega) (by omega)]; exact hC.2
  · rw [hR _ (by omega) (by omega)]; exact hH.2
  · rw [hR _ (by omega) (by omega), hB _ le_rfl, hC.1]; exact hC.2
  · rw [hR _ (by omega) (by omega), hB _ (by omega), hH.1]; exact hH.2
  · rw [hR _ le_rfl (by omega), h0]; simp
  · rw [hR _ (by omega) (by omega), h1]; simp
  · simp only [replayView, hR nR le_rfl (by omega), hR (nR + 1) (by omega) (by omega),
      hR (nR + 3) (by omega) (by omega), hR (nR + 5) (by omega) (by omega), hB nB le_rfl,
      hB (nB + 1) (by omega), h0, h1]
    simp

/-- `logH` keeps the extractor's saved copies of the adversary's registers: the run-1
invariant that needs no assumption on `TA`, which is how `forkE_bound` holds for every `TA`
(for `TA ≥ 2 ^ w` the logs are shorter than `TA`; see `forkE_bound`). -/
theorem logH_safeSaved (C : CostModel) (nR nB k : ℕ) (s₀ : State w) :
    HandlerSafe tapeSpec C (advSpec k) (logH (w := w) nR nB) (Footprint.above nR nB)
      (fun s => ∀ i < nR, s.regs (nR + 7 + i) = s₀.regs i) (1 + C.memStore + C.bin .add) 0 :=
  (logH_safe C nR nB k).withInv
    (fun s s' h hs i hi => by
      rw [← h.1 _ (by simp only [Footprint.above]; omega)]; exact hs i hi)
    (fun o dsts args cs s τ s' t d p hs he i hi => by
      obtain ⟨d', rfl, hd'⟩ := callSite_single cs
      have hf := fillReg_cases nR o
      rw [he.frame_reg fun hw => by
        simp only [logH, List.headD_cons, Writes_seq, Stmt.Writes, List.mem_singleton] at hw
        rcases hw with h | h | h
        · subst h; omega
        · exact h
        · exact absurd h (natNe (by omega))]
      exact hs i hi)

/-! ## Resources, worst case -/

/-- **The extractor's worst-case resources**, for every adversary within its worst-case
contract: time `forkTime` (linear in `TA`), net memory `2·TA + 2·DA` (the two logs and two
runs), peak `2·TA + max MA 0 + max DA 0`.

It assumes nothing on `TA`, and is informative only for `TA < 2 ^ w`. The log length is the
word `BitVec.ofNat w TA`, so for `TA ≥ 2 ^ w` the logs have length `TA % 2 ^ w`, the
extractor faults once the adversary makes more calls than that to either oracle (even for an
adversary meeting its contract), and the bound covers only the runs that still terminate. `forkE_spec` and
`forkE_dist` assume `TA + 1 < 2 ^ w`, where every run of a contract-meeting adversary
terminates. -/
theorem forkE_bound (C : CostModel) {nR nB TA k : ℕ} {A : Stmt AdvIdx w} {P : State w → Prop} {DA MA : ℤ}
    (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    (hB : A.Bound (advSpec k) C P TA DA MA)
    (hP : ∀ s s', (Footprint.above nR nB).AgreeOff s s' → P s → P s') :
    (forkE nR nB TA A).Bound tapeSpec C (fun s => P s ∧ ∀ b < nB, s.bufs b = #[])
      (forkTime (w := w) C nR nB TA) (2 * TA + DA + DA) (2 * TA + max MA 0 + max DA 0) := by
  rintro s τ s' t d p ⟨hP₀, hs₀⟩ he
  cases he with
  | seq e₀ he =>
    cases he with
    | seq e₁ he =>
      cases he with
      | seq e₂ e₃ =>
        -- setup
        have hq₀ := e₀.transcript_nil_of_queryFree (c := setupF nR nB TA)
          ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, copyRegs_queryFree _ _ _⟩
        subst hq₀
        have ht₀ := e₀.time_le_staticTime_of_loopFree
          ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, copyRegs_loopFree _ _ _⟩
        obtain ⟨s₁, t₀, d₀, p₀, e₀', hd₀, hp₀, -, hsv₁, -, hag₁⟩ := setupF_exec C nR nB TA s
        obtain ⟨rfl, -, rfl, rfl⟩ := e₀'.deterministic e₀
        -- run 1
        have hh₁ := logH_safeSaved C nR nB k s
        obtain ⟨τa, sa', ta, pa, -, -, hI₁', -, -⟩ := Exec.subst_sim hh₁ hc hw e₁ hsv₁ (.refl _)
        obtain ⟨ht₁, hd₁, hp₁⟩ := Stmt.Bound.subst hh₁ hc hw (by omega) hB _ _ _ _ _ _
          ⟨hsv₁, hP _ _ hag₁.symm hP₀⟩ e₁
        -- rewind
        have hq₂ := e₂.transcript_nil_of_queryFree (c := midF nR nB)
          ⟨trivial, copyRegs_queryFree _ _ _, freeBufs_queryFree _⟩
        subst hq₂
        have ht₂ := e₂.time_le_staticTime_of_loopFree
          ⟨trivial, copyRegs_loopFree _ _ _, freeBufs_loopFree _⟩
        obtain ⟨s₂, t₂', d₂', p₂', e₂', hd₂, hp₂, hag₂, -, -, -⟩ := midF_exec' C hI₁' hs₀
        obtain ⟨rfl, -, rfl, rfl⟩ := e₂'.deterministic e₂
        -- run 2
        obtain ⟨ht₃, hd₃, hp₃⟩ := Stmt.Bound.subst (replayH_safe C nR nB k) hc hw
          (by simp only [replayK]; omega) hB _ _ _ _ _ _ ⟨trivial, hP _ _ hag₂.symm hP₀⟩ e₃
        simp only [forkTime]
        refine ⟨by omega, by push_cast at *; omega, by push_cast at *; omega⟩

/-! ## The extractor's specification -/

/-- **The forking extractor's triple.** Against the uniform tape, from the adversary's
precondition (with its buffers empty), the extractor terminates almost surely with the
adversary's postcondition, in expected time at most `forkTime C nR nB TA` (setup,
`(1 + C.memStore + C.bin .add) · TA`, the rewind, `replayK C · TA`), net memory `2·TA + 2·DA`
and peak `2·TA + max MA 0 + max DA 0`. Almost-sure termination of each run is the linking
theorem `ProbTriple.subst`: run 1 against `logIdeal TA` (`AdvContract.probTriple_record`),
run 2 against `replayImpl` (`AdvContract.probTriple`, since `replayImpl` is lossless). -/
theorem forkE_spec (C : CostModel) {nR nB TA k : ℕ} (hTA : TA + 1 < 2 ^ w)
    {A : Stmt AdvIdx w} {P Q : State w → Prop} {DA MA : ℤ}
    (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    (hA : A.AdvContract (advSpec k) C P Q TA DA MA)
    (hP : ∀ s s', (Footprint.above nR nB).AgreeOff s s' → P s → P s')
    (hQ : ∀ s s', (Footprint.above nR nB).AgreeOff s s' → Q s → Q s') :
    ProbTriple tapeSpec uniformImpl C (fun s _ => P s ∧ ∀ b < nB, s.bufs b = #[])
      (forkE nR nB TA A) (fun s _ => Q s) (forkTime (w := w) C nR nB TA) (2 * TA + DA + DA)
      (2 * TA + max MA 0 + max DA 0) := by
  refine ProbTriple.of_mass_bound (fun s₀ σ₀ hs₀ => ?_) (forkE_bound C hc hw hA.bound hP)
    (fun _ _ h => h)
  obtain ⟨hP₀, hb₀⟩ := hs₀
  have h₀ : ProbTriple tapeSpec uniformImpl C (fun s _ => s = s₀) (setupF nR nB TA)
      (fun s σ => logInv nR nB TA s₀ s ∧
        (P s ∧ ((fun s _ => ((), logView nR nB s)) s σ).2 = fun _ => []))
      ((setupF (w := w) nR nB TA).staticTime C) (2 * TA) (2 * TA) := by
    refine ProbTriple.of_exec fun s σ hs => ?_
    subst hs
    obtain ⟨s₁, t, d, p, e, hd, hp, hI, -, hL, hag⟩ := setupF_exec C nR nB TA s
    exact ⟨s₁, t, d, p, e, ⟨hI (by omega), hP _ _ hag.symm hP₀, hL⟩, hd, hp, by
      exact_mod_cast e.time_le_staticTime_of_loopFree
        ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, copyRegs_loopFree _ _ _⟩⟩
  have h₁ := ProbTriple.subst (logH_implements C nR nB TA k (by omega) s₀) (by omega) hc hw
    (fun s s' _ h hq => hQ s s' h hq)
    (hA.probTriple_record (advIdeal_lossless k) (q := fun _ => TA) (fun _ => le_rfl))
  have h₂ : ProbTriple tapeSpec uniformImpl C (fun s _ => logInv nR nB TA s₀ s ∧ Q s)
      (midF nR nB) (fun s _ => replayInv nR nB TA s ∧ P s)
      ((midF (w := w) nR nB).staticTime C) 0 0 := by
    refine ProbTriple.of_exec fun s σ hs => ?_
    obtain ⟨s₂, t, d, p, e, hd, hp, hag, hI, -, -⟩ := midF_exec C hs.1 hb₀
    exact ⟨s₂, t, d, p, e, ⟨hI, hP _ _ hag.symm hP₀⟩, hd, hp, by
      exact_mod_cast e.time_le_staticTime_of_loopFree
        ⟨trivial, copyRegs_loopFree _ _ _, freeBufs_loopFree _⟩⟩
  have h₃ := ProbTriple.subst (replayH_implements C nR nB TA k hTA)
    (by simp only [replayK]; omega) hc hw (fun s s' _ h hq => hQ s s' h hq)
    (hA.probTriple (replayImpl_lossless k))
  have H := h₀.seq (h₁.seq (h₂.seq h₃))
  exact wp_ind_eq_one_mono (H s₀ σ₀ rfl).1 fun r σ' h => h.1.2

/-! ## The relation between the two runs -/

theorem Query.ext' {q₁ q₂ : Query AdvIdx w} (ho : q₁.o = q₂.o) (ha : q₁.arg = q₂.arg)
    (hans : q₁.ans = q₂.ans) : q₁ = q₂ := by
  cases q₁; cases q₂; simp_all

/-- The replay state a first run with transcript `τ` leaves: its coins and its hash answers
in order, cursors at zero. -/
def replayStart (τ : Transcript AdvIdx w) : ReplaySt w :=
  ⟨(ansLog τ .coin).map (·.headD 0), (ansLog τ .hash).map (·.headD 0), 0, 0⟩

/-- Run 1's ghost along a transcript: the logs grow by exactly the transcript's answers. -/
theorem logStep_steps {TA : ℕ} {x y : Unit × (AdvIdx → List (List (Word w)))}
    {τ : Transcript AdvIdx w} (h : Steps (logStep TA) x τ y) :
    y.2 = fun k => x.2 k ++ ansLog τ k := by
  induction h with
  | nil => funext k; simp
  | @cons x y z q τ hs _ ih =>
    rw [ih, hs.2]
    funext k
    rw [ansLog_cons]
    by_cases hk : q.o = k
    · subst hk; simp
    · simp [Function.update_of_ne (Ne.symm hk), hk]

/-- One more interaction of a prefix. -/
theorem ansLog_take_succ {τ : Transcript AdvIdx w} {i : ℕ} (hi : i < τ.length) (k : AdvIdx) :
    ansLog (τ.take (i + 1)) k = ansLog (τ.take i) k ++ ansLog [τ[i]] k := by
  rw [List.take_succ_eq_append_getElem hi, ansLog_append]

/-- Position `i` of a transcript, seen from its oracle's log. -/
theorem ansLog_at {τ : Transcript AdvIdx w} {i : ℕ} (hi : i < τ.length) (k : AdvIdx)
    (hk : τ[i].o = k) :
    ansLog τ k = ansLog (τ.take i) k ++ τ[i].ans :: ansLog (τ.drop (i + 1)) k := by
  conv_lhs => rw [← List.take_append_drop i τ, List.drop_eq_getElem_cons hi]
  rw [ansLog_append, ansLog_cons, ite_eq_left_of_eq_true _ _ (eq_true hk)]

theorem getD_headD_at {τ : Transcript AdvIdx w} {i : ℕ} (hi : i < τ.length) (k : AdvIdx)
    (hk : τ[i].o = k) :
    (ansLog (τ.take i) k).length < ((ansLog τ k).map (·.headD 0)).length ∧
      ((ansLog τ k).map (·.headD 0)).getD (ansLog (τ.take i) k).length 0 = τ[i].ans.headD 0 := by
  rw [ansLog_at hi k hk]
  refine ⟨by simp, ?_⟩
  simp [List.getD_eq_getElem?_getD]

/-- **The fork point.** Two runs of the same adversary from the same state, the second
answered along the replay relation from the first run's log: for every hash query of the
first run (in particular the last one, the fork), the second run has the same interactions
before it and asks the same hash question there. Coins and hash answers before the query
are replayed, so by replay determinism (`Exec.next_query_eq`, from `Exec.coherent`) the two
runs cannot diverge before it. -/
theorem replay_fork_point {C : CostModel} {k : ℕ} {A : Stmt AdvIdx w} {s s₁ s₂ : State w}
    {τ₁ τ₂ : Transcript AdvIdx w} {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (e₁ : Exec (advSpec k) C A s τ₁ s₁ t₁ d₁ p₁) (e₂ : Exec (advSpec k) C A s τ₂ s₂ t₂ d₂ p₂)
    {st : ReplaySt w} (hst : Steps replayStep (replayStart τ₁) τ₂ st) {j : ℕ}
    (hj : j < τ₁.length) (hhash : τ₁[j].o = .hash) :
    ∃ hj₂ : j < τ₂.length, τ₂.take j = τ₁.take j ∧ τ₂[j].o = .hash ∧ τ₂[j].arg = τ₁[j].arg := by
  classical
  let X : ℕ → ReplaySt w := fun i => ⟨(replayStart τ₁).coins, (replayStart τ₁).answers,
    (ansLog (τ₁.take i) .coin).length, (ansLog (τ₁.take i) .hash).length⟩
  have claim : ∀ i ≤ j, τ₂.take i = τ₁.take i ∧ Steps replayStep (X i) (τ₂.drop i) st := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by simp, by simpa [X, replayStart] using hst⟩
    | succ i ih =>
      intro hij
      obtain ⟨ht, hs⟩ := ih (by omega)
      have hi₁ : i < τ₁.length := by omega
      have hi₂ : i < τ₂.length := e₁.lt_length_of_take_eq e₂ hi₁ ht.symm
      obtain ⟨ho, ha⟩ := e₁.next_query_eq e₂ hi₁ hi₂ ht.symm
      rw [List.drop_eq_getElem_cons hi₂] at hs
      cases hs with
      | @cons _ y _ _ _ hstep hrest =>
        have hlen1 : τ₁[i].ans.length = 1 := (e₁.query_arity _ (List.getElem_mem hi₁)).2
        have hans1 : τ₁[i].ans = [τ₁[i].ans.headD 0] := by
          obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hlen1; rw [hv]; rfl
        have hsucc : ∀ k', (ansLog (τ₁.take (i + 1)) k').length =
            (ansLog (τ₁.take i) k').length + (if τ₁[i].o = k' then 1 else 0) := by
          intro k'; rw [ansLog_take_succ hi₁, List.length_append, ansLog_cons]; split_ifs <;> simp
        suffices H : τ₂[i].ans = τ₁[i].ans ∧ y = X (i + 1) by
          obtain ⟨hans, rfl⟩ := H
          refine ⟨?_, hrest⟩
          rw [List.take_succ_eq_append_getElem hi₂, List.take_succ_eq_append_getElem hi₁, ht,
            Query.ext' ho.symm ha.symm hans]
        cases hk : τ₁[i].o with
        | coin =>
          obtain ⟨hlt, hget⟩ := getD_headD_at hi₁ .coin hk
          have ho2 : τ₂[i].o = .coin := ho ▸ hk
          simp only [replayStep, ho2, X, replayStart, hlt, ↓reduceIte] at hstep
          obtain ⟨hans, rfl⟩ := hstep
          refine ⟨by rw [hans, hget, ← hans1], ?_⟩
          simp only [X, replayStart, hsucc, hk]
          simp
        | hash =>
          obtain ⟨-, hget⟩ := getD_headD_at hi₁ .hash hk
          have hmem : τ₁[j] ∈ τ₁.drop (i + 1) :=
            List.mem_drop_iff_getElem.mpr ⟨j - (i + 1), by omega, by congr 1; omega⟩
          have hN : 0 < (ansLog (τ₁.drop (i + 1)) .hash).length := by
            simp only [ansLog, List.length_map]
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem, by simpa using hhash⟩)
          have hlt : (ansLog (τ₁.take i) .hash).length + 1 <
              ((ansLog τ₁ .hash).map (·.headD 0)).length := by
            rw [ansLog_at hi₁ .hash hk]; simp; omega
          have ho2 : τ₂[i].o = .hash := ho ▸ hk
          simp only [replayStep, ho2, X, replayStart, hlt, ↓reduceIte] at hstep
          obtain ⟨hans, rfl⟩ := hstep
          refine ⟨by rw [hans, hget, ← hans1], ?_⟩
          simp only [X, replayStart, hsucc, hk]
          simp
  obtain ⟨ht, -⟩ := claim j le_rfl
  have hj₂ : j < τ₂.length := e₁.lt_length_of_take_eq e₂ hj ht.symm
  obtain ⟨ho, ha⟩ := e₁.next_query_eq e₂ hj hj₂ ht.symm
  exact ⟨hj₂, ht, ho ▸ hhash, ha.symm⟩

/-- Run 2's invariant with the first output kept in its register. -/
def replayInvV (nR nB TA : ℕ) (v₁ : Word w) (s : State w) : Prop :=
  replayInv nR nB TA s ∧ s.regs (nR + 6) = v₁

theorem replayH_safeV (C : CostModel) (nR nB TA k : ℕ) (hTA : TA + 1 < 2 ^ w) (v₁ : Word w) :
    HandlerSafe tapeSpec C (advSpec k) (replayH (w := w) nR nB) (Footprint.above nR nB)
      (replayInvV nR nB TA v₁) (replayK C) 0 :=
  (replayH_safe C nR nB k).withInv
    (fun s s' h hs => ⟨replayInv_local nR nB TA s s' h hs.1,
      by rw [← h.1 (nR + 6) (by simp [Footprint.above])]; exact hs.2⟩)
    (fun o dsts args cs s τ s' t d p hs he => by
      refine ⟨replayH_keeps C nR nB TA k hTA cs hs.1 he, ?_⟩
      obtain ⟨d', rfl, hd'⟩ := callSite_single cs
      have hne : nR + 6 ≠ d' := by omega
      rw [he.frame_reg fun hw => by cases o <;> simp [replayH, Stmt.Writes, hne] at hw]
      exact hs.2)

/-- **The two runs inside the extractor** (a support fact). Every terminating run of
`forkE nR nB TA A` from `s` (with the adversary's buffers empty) is made of two runs
of `A` itself, both from `s`: the extractor's register `nR + 6` holds the first run's
output, its final state agrees with the second run's off the footprint, and the second
run's answers follow the replay relation from the first run's log. `replayStep` accepts any
fresh answer, so this says nothing about the law of the fork answer; that is
`forkE_dist`. -/
theorem forkE_runs (C : CostModel) {nR nB TA k : ℕ} (hnR : 0 < nR) (hTA : TA + 1 < 2 ^ w)
    {A : Stmt AdvIdx w} (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ}
    (he : Exec tapeSpec C (forkE nR nB TA A) s τ s' t d p)
    (hs : ∀ b < nB, s.bufs b = #[]) :
    ∃ (τ₁ τ₂ : Transcript AdvIdx w) (r₁ r₂ : Outcome w) (st : ReplaySt w),
      Exec (advSpec k) C A s τ₁ r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2 ∧
      Exec (advSpec k) C A s τ₂ r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2 ∧
      s'.regs (nR + 6) = r₁.1.regs 0 ∧ (Footprint.above nR nB).AgreeOff r₂.1 s' ∧
      Steps replayStep (replayStart τ₁) τ₂ st := by
  cases he with
  | seq e₀ he =>
    cases he with
    | seq e₁ he =>
      cases he with
      | seq e₂ e₃ =>
        have hq₀ := e₀.transcript_nil_of_queryFree (c := setupF nR nB TA)
          ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, copyRegs_queryFree _ _ _⟩
        subst hq₀
        obtain ⟨s₁, t₀, d₀, p₀, e₀', -, -, hI₁, -, hL₁, hag₁⟩ := setupF_exec C nR nB TA s
        obtain ⟨rfl, -, -, -⟩ := e₀'.deterministic e₀
        -- run 1, projected to a run of `A` from `s`, with its log
        obtain ⟨τ₁, sa₁, ta₁, pa₁, ea₁, hagr₁, hI₁', -, -, hst₁⟩ :=
          Exec.subst_sim_track (logH_implements C nR nB TA k (by omega) s).toHandlerSafe
            (logH_tracks C nR nB TA k (by omega) s) hc hw e₁ (hI₁ (by omega)) hag₁.symm
        have hlog := logStep_steps hst₁
        simp only [hL₁, List.nil_append] at hlog
        -- the rewind
        have hq₂ := e₂.transcript_nil_of_queryFree (c := midF nR nB)
          ⟨trivial, copyRegs_queryFree _ _ _, freeBufs_queryFree _⟩
        subst hq₂
        obtain ⟨s₂, t₂, d₂, p₂, e₂', -, -, hag₂, hI₂, hout, hview⟩ := midF_exec C hI₁' hs
        obtain ⟨rfl, -, -, -⟩ := e₂'.deterministic e₂
        -- run 2, projected to a run of `A` from `s`, along the replay relation
        obtain ⟨τ₂, sa₂, ta₂, pa₂, ea₂, hagr₂, hI₃, -, -, hst₂⟩ :=
          Exec.subst_sim_track (replayH_safeV C nR nB TA k hTA _) (Inv := replayInvV nR nB TA _)
            ⟨(replayH_tracks C nR nB TA k hTA).1, fun o dsts args cs s τ s' t d p hs he =>
              (replayH_tracks C nR nB TA k hTA).2 o dsts args cs s τ s' t d p hs.1 he⟩
            hc hw e₃ ⟨hI₂, rfl⟩ hag₂.symm
        have hstart : replayView nR nB s₂ = replayStart τ₁ := by
          have hc' := congrFun hlog .coin
          have hh' := congrFun hlog .hash
          simp only [logView, logBuf, fillReg] at hc' hh'
          rw [hview, replayStart, ← hc', ← hh']
          simp [Function.comp_def]
        rw [hstart] at hst₂
        refine ⟨τ₁, τ₂, (sa₁, ta₁, _, pa₁), (sa₂, ta₂, _, pa₂), _, ea₁, ea₂, ?_, hagr₂, hst₂⟩
        rw [hI₃.2, hout, hagr₁.1 0 (by simp [Footprint.above]; omega)]

/-- **The extractor forks.** In every terminating run of the extractor there are two runs of
the adversary's own code from the extractor's start state such that, for every hash query
of the first run (in particular its last one, the fork point), the second run has the same
interactions before it and asks the same hash question there; the first run's output is in
register `nR + 6` and the second run's final state is the extractor's off the footprint.
Same coins and same answers, same behaviour: the replayed prefix forces the same question.

This is a support fact: its conclusion also holds for an extractor that runs `A` once and
takes `τ₂ := τ₁`. That the second run really is a fresh fork is the law `forkE_dist` and its
consequence `toyA_fork_collision`. -/
theorem forkE_forks (C : CostModel) {nR nB TA k : ℕ} (hnR : 0 < nR) (hTA : TA + 1 < 2 ^ w)
    {A : Stmt AdvIdx w} (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    {s s' : State w} {τ : Transcript TapeOp w} {t : ℕ} {d p : ℤ}
    (he : Exec tapeSpec C (forkE nR nB TA A) s τ s' t d p)
    (hs : ∀ b < nB, s.bufs b = #[]) :
    ∃ (τ₁ τ₂ : Transcript AdvIdx w) (r₁ r₂ : Outcome w),
      Exec (advSpec k) C A s τ₁ r₁.1 r₁.2.1 r₁.2.2.1 r₁.2.2.2 ∧
      Exec (advSpec k) C A s τ₂ r₂.1 r₂.2.1 r₂.2.2.1 r₂.2.2.2 ∧
      s'.regs (nR + 6) = r₁.1.regs 0 ∧ (Footprint.above nR nB).AgreeOff r₂.1 s' ∧
      ∀ j (hj : j < τ₁.length), τ₁[j].o = .hash →
        ∃ hj₂ : j < τ₂.length, τ₂.take j = τ₁.take j ∧ τ₂[j].o = .hash ∧
          τ₂[j].arg = τ₁[j].arg := by
  obtain ⟨τ₁, τ₂, r₁, r₂, st, e₁, e₂, hout, hag, hst⟩ := forkE_runs C hnR hTA hc hw he hs
  exact ⟨τ₁, τ₂, r₁, r₂, e₁, e₂, hout, hag, fun j hj hh => replay_fork_point e₁ e₂ hst hj hh⟩

/-! ## The law of the extractor -/

/-- The replay state a first run's answer log leaves: its coins and its hash answers in
order, cursors at zero (`replayStart`, read off the record's log). -/
def replayOf (L : AdvIdx → List (List (Word w))) : ReplaySt w :=
  ⟨(L .coin).map (·.headD 0), (L .hash).map (·.headD 0), 0, 0⟩

theorem replayStart_eq_replayOf (τ : Transcript AdvIdx w) :
    replayStart τ = replayOf (ansLog τ) := rfl

/-- The rewind reads the logs as `replayOf` of the log view. -/
theorem replayOf_logView (nR nB : ℕ) (s : State w) :
    replayOf (logView nR nB s) = ⟨(s.bufs nB).toList.take (s.regs (nR + 3)).toNat,
      (s.bufs (nB + 1)).toList.take (s.regs (nR + 5)).toNat, 0, 0⟩ := by
  simp [replayOf, logView, logBuf, fillReg, Function.comp_def]

/-- `replayH` implements `replayImpl` with the first output kept in its register. -/
theorem replayH_implementsV (C : CostModel) (nR nB TA k : ℕ) (hTA : TA + 1 < 2 ^ w)
    (v₁ : Word w) :
    Implements tapeSpec uniformImpl C (advSpec k) replayImpl (replayH (w := w) nR nB)
      (Footprint.above nR nB) (fun s _ => replayView nR nB s) (replayInvV nR nB TA v₁)
      (replayK C) 0 where
  toHandlerSafe := replayH_safeV C nR nB TA k hTA v₁
  α_local _ s s' h := replayView_local nR nB s s' h
  dist _ _ _ cs _ _ hs φ := replayH_dist hTA cs hs.1 φ

/-- **The law of the extractor.** For every observable `f v s'` of the first run's output
`v` (register `nR + 6`) and the final state `s'`, blind to the extractor's footprint, the
extractor's expectation against the uniform tape is the two-stage experiment: run `A` from
`s` against `logIdeal TA` (fresh answers, logged), then run `A` again from `s` against
`replayImpl` started at the first run's log (coins replayed by position while the log lasts,
every hash answer before the last replayed, the last hash query and every later hash query
answered freshly), and read `f` at the first output and the second run's final state.

`hTA` keeps the replay cursors from wrapping; see the module docstring for why it is stated
on the time bound `TA`.

An equality, not a bound: the extractor's code induces exactly this joint law of the two
runs. Proof: the setup and the rewind are deterministic (`wp_seq_of_exec_nil`), and each
run is an instance of the coupling `Implements.coupled`, run 1 through `logH_implements`
and run 2 through `replayH_implementsV` with the first output in the invariant. -/
theorem forkE_dist (C : CostModel) {nR nB TA k : ℕ} (hnR : 0 < nR) (hTA : TA + 1 < 2 ^ w)
    {A : Stmt AdvIdx w} (hc : A.Avoids (Footprint.above nR nB)) (hw : A.WellArity (advSpec k))
    {s : State w} (hs : ∀ b < nB, s.bufs b = #[])
    (f : Word w → State w → ℝ≥0∞) (hf : ∀ v, (Footprint.above nR nB).Blind (f v)) :
    wp tapeSpec uniformImpl C (forkE nR nB TA A) s () (fun r _ => f (r.1.regs (nR + 6)) r.1) =
      wp (advSpec k) (logIdeal TA) C A s ((), fun _ => []) (fun r₁ L =>
        wp (advSpec k) replayImpl C A s (replayOf L.2) (fun r₂ _ => f (r₁.1.regs 0) r₂.1)) := by
  classical
  obtain ⟨s₁, t₀, d₀, p₀, e₀, -, -, hI₁, -, hL₁, hag₁⟩ := setupF_exec C nR nB TA s
  unfold forkE
  refine (wp_seq_of_exec_nil e₀ () (fun s' _ => f (s'.regs (nR + 6)) s')).trans ?_
  rw [wp_seq]
  simp only [seqOut]
  -- run 1, coupled with `A` against the logged ideal oracle
  have hcp := (logH_implements C nR nB TA k (by omega) s).coupled hc hw hag₁.symm
    (hI₁ (by omega)) ()
  have key := hcp.eq
    (f := fun x => wp tapeSpec uniformImpl C (midF nR nB ;; A.subst (replayH nR nB)) x.1.1 x.2
      (fun r _ => f (r.1.regs (nR + 6)) r.1))
    (g := fun y => wp (advSpec k) replayImpl C A s (replayOf y.2.2.2)
      (fun r₂ _ => f (y.2.1.1.regs 0) r₂.1)) ?_
  · simp only [hL₁] at key
    exact key
  rintro ⟨⟨s', t', d', p'⟩, ⟨⟩⟩ ⟨τ₁, ⟨sa, ta, da, pa⟩, ρ'⟩ ⟨hρ, hag, hI, -, -, -⟩
  simp only at hρ hag hI ⊢
  -- the rewind
  obtain ⟨s₂, t₂, d₂, p₂, e₂, -, -, hag₂, hI₂, hout, hview⟩ := midF_exec C hI hs
  rw [wp_seq_of_exec_nil e₂ () (fun s'' _ => f (s''.regs (nR + 6)) s'')]
  -- run 2, coupled with `A` against the replaying oracle
  have hcp₂ := (replayH_implementsV C nR nB TA k hTA (s'.regs 0)).coupled hc hw hag₂.symm
    ⟨hI₂, hout⟩ ()
  have key₂ := hcp₂.eq (f := fun x => f (x.1.1.regs (nR + 6)) x.1.1)
    (g := fun y => f (s'.regs 0) y.2.1.1) (by
      rintro x y ⟨-, hag', hI', -⟩
      rw [hI'.2]; exact (hf _ _ _ hag').symm)
  refine key₂.trans ?_
  rw [hρ, replayOf_logView, ← hview, hag.1 0 (by simp [Footprint.above]; omega)]

/-! ## An executable run -/

/-- A toy adversary over four registers: one coin `c`, the hash of `c` twice, then the hash of
its input (register `0`), and the output `H(c) xor H(input)` in register `0`. -/
def toyA : Stmt AdvIdx 8 :=
  .query .coin [1] [] ;; .query .hash [2] [1] ;; .query .hash [3] [1] ;; .query .hash [3] [0] ;;
    .bin .xor 0 2 3

/-- A fixed tape: word `i` is `17 i + 5`. -/
def toyTape : RandomTape 8 := fun i => BitVec.ofNat 8 (17 * i + 5)

/-- The static discipline, decided: the adversary avoids the extractor's footprint and is
well-shaped, and so is the extractor. -/
example : toyA.Avoids (Footprint.above 4 2) ∧ toyA.WellArity (advSpec 1) ∧
    (forkE 4 2 8 toyA).WellArity tapeSpec := by decide

/-- **The extractor on the toy adversary**, against the fixed tape. Run 1 draws the coin
`5` and the hash answers `22`, `39`, `56`; its output `22 ⊕ 56` is saved in register
`nR + 6 = 10`. Run 2 replays the coin and the first two hash answers and answers the fork
query (the last hash query, on the restored input) freshly with `73`, so its output is
`22 ⊕ 73`. Five tape draws in all, time `66`, and net and peak memory `16 = 2 · TA`: the
two logs, resized to length `TA` by the extractor's own code. -/
example : (run tapeSpec CostModel.unit (tapeD toyTape) 40 (forkE 4 2 8 toyA) (State.init 8) 0).map
    (fun r => (r.1.regs 10, r.1.regs 0, r.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2)) =
      some (22 ^^^ 56, 22 ^^^ 73, 5, 66, 16, 16) := by
  decide

/-- The cursors after the run: one coin and two hash answers were replayed. -/
example : (run tapeSpec CostModel.unit (tapeD toyTape) 40 (forkE 4 2 8 toyA) (State.init 8) 0).map
    (fun r => (r.1.regs 4, r.1.regs 5)) = some (1, 2) := by
  decide

/-- The fill registers after the run: one coin and three hash answers were logged. -/
example : (run tapeSpec CostModel.unit (tapeD toyTape) 40 (forkE 4 2 8 toyA) (State.init 8) 0).map
    (fun r => (r.1.regs 7, r.1.regs 9)) = some (1, 3) := by
  decide

/-- The proved worst-case bound at the uniform table: `forkTime` is `106` here, against the
`66` of this run. -/
example : forkTime (w := 8) CostModel.unit 4 2 8 = 106 := by decide

/-- **The contract is satisfiable**: `toyA` meets `Stmt.AdvContract` (four calls and one `xor`,
no memory; straight-line code against any lossless oracle terminates). A non-vacuity check of
the contract's `ast` premise. -/
theorem toyA_contract (C : CostModel) :
    toyA.AdvContract (advSpec 1) C (fun _ => True) (fun _ => True) (4 + C.bin .xor) 0 0 where
  bound s τ s' t d p _ he := by
    cases he with
    | seq h₁ h₂ =>
      cases h₁
      cases h₂ with
      | seq h₃ h₄ =>
        cases h₃
        cases h₄ with
        | seq h₅ h₆ =>
          cases h₅
          cases h₆ with
          | seq h₇ h₈ =>
            cases h₇
            cases h₈
            exact ⟨by omega, by simp, by simp⟩
  ast ρ J hJ s ρ₀ _ := by
    have hq : ∀ (o : AdvIdx) (d : Reg) (args : List Reg), args.length = (advSpec 1).dom o →
        ProbTriple (advSpec 1) J C (fun _ _ => True) (.query o [d] args) (fun _ _ => True)
          1 0 0 :=
      fun o d args ha => ProbTriple.query_of_lossless hJ ha rfl (List.nodup_singleton d)
        fun _ _ _ _ _ _ _ => trivial
    have hb := ProbTriple.of_triple (I := J) (Triple.bin (S := advSpec 1) (C := C)
      (P := fun _ => True) (Q := fun _ => True) (op := .xor) (d := 0) (a := 2) (b := 3)
      fun _ _ => trivial) (fun _ => True)
    have h := (hq .coin 1 [] rfl).seq ((hq .hash 2 [1] rfl).seq ((hq .hash 3 [1] rfl).seq
      ((hq .hash 3 [0] rfl).seq (hb.conseq (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun _ _ _ => trivial) le_rfl le_rfl le_rfl))))
    exact wp_ind_eq_one_mono (h s ρ₀ trivial).1 fun _ _ _ => trivial

/-- **`forkE_spec` instantiated** on `toyA` at the unit cost table (`TA = 5`): the extractor's
`ProbTriple` against the uniform tape, with all of `forkE_spec`'s hypotheses discharged. -/
theorem toyA_forkE_spec :
    ProbTriple tapeSpec uniformImpl CostModel.unit
      (fun s _ => True ∧ ∀ b < 2, s.bufs b = #[]) (forkE 4 2 5 toyA)
      (fun _ _ => True) (forkTime (w := 8) CostModel.unit 4 2 5) (2 * 5 + 0 + 0)
      (2 * 5 + max 0 0 + max 0 0) :=
  forkE_spec CostModel.unit (by norm_num) (by decide) (by decide)
    (toyA_contract CostModel.unit) (fun _ _ _ h => h) (fun _ _ _ h => h)

/-! ## The fork answer is fresh: an exact probability -/

/-- A coin call of the adversary, as one step of its oracle. -/
theorem wpT_coin {σ : Type} {C : CostModel} {k : ℕ} (I : Impl AdvIdx σ w) (d : Reg)
    (s : State w) (σ₀ : σ) (f : Transcript AdvIdx w → Outcome w → σ → ℝ≥0∞) :
    wpT (advSpec k) I C (.query .coin [d] []) s σ₀ f =
      I.callExp (advSpec k) .coin [] σ₀
        (fun a σ' => f [⟨.coin, [], a⟩] (s.setRegs [d] a, 1, 0, 0) σ') :=
  wpT_query_callExp I s σ₀ rfl rfl (List.nodup_singleton d) f

/-- A one-word hash call of the adversary, as one step of its oracle. -/
theorem wpT_hash {σ : Type} {C : CostModel} (I : Impl AdvIdx σ w) (d x : Reg)
    (s : State w) (σ₀ : σ) (f : Transcript AdvIdx w → Outcome w → σ → ℝ≥0∞) :
    wpT (advSpec 1) I C (.query .hash [d] [x]) s σ₀ f =
      I.callExp (advSpec 1) .hash [s.regs x] σ₀
        (fun a σ' => f [⟨.hash, [s.regs x], a⟩] (s.setRegs [d] a, 1, 0, 0) σ') :=
  wpT_query_callExp I s σ₀ rfl rfl (List.nodup_singleton d) f

theorem wpT_bin {ι σ : Type} {S : OSpec ι} {C : CostModel} {I : Impl ι σ w} (op : BinOp)
    (d a b : Reg) (s : State w) (σ₀ : σ) (f : Transcript ι w → Outcome w → σ → ℝ≥0∞) :
    wpT S I C (.bin op d a b) s σ₀ f =
      f [] (s.setReg d (op.eval (s.regs a) (s.regs b)), C.bin op, 0, 0) σ₀ :=
  wpT_of_exec_nil (r := (_, _, _, _)) .bin f

/-- One call of run 1's oracle: a fresh uniform word, logged, while the oracle's log has
room. -/
theorem logIdeal_callExp (TA k : ℕ) (o : AdvIdx) (x : List (Word w))
    (L : AdvIdx → List (List (Word w)))
    (φ : List (Word w) → Unit × (AdvIdx → List (List (Word w))) → ℝ≥0∞) :
    (logIdeal TA).callExp (advSpec k) o x ((), L) φ =
      if (L o).length < TA then
        ∑ v, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * φ [v] ((), Function.update L o (L o ++ [[v]]))
      else 0 := by
  split
  · rename_i h
    have hJ : logIdeal (w := w) TA o x ((), L) = (uniformPMF w).map fun v =>
        some ([v], ((), Function.update L o (L o ++ [[v]]))) := by
      simp only [logIdeal, Impl.record, h, ↓reduceIte, advIdeal, PMF.map_comp]; rfl
    rw [Impl.callExp_map hJ, uniformPMF_expect]
    simp
  · rename_i h
    exact Impl.callExp_none (by simp only [logIdeal, Impl.record, h, ↓reduceIte]) φ

/-- One coin call of run 2's oracle: replayed while the coin log lasts, then fresh. -/
theorem replayImpl_callExp_coin (k : ℕ) (x : List (Word w)) (st : ReplaySt w)
    (φ : List (Word w) → ReplaySt w → ℝ≥0∞) :
    replayImpl.callExp (advSpec k) .coin x st φ =
      if st.iC < st.coins.length then φ [st.coins.getD st.iC 0] { st with iC := st.iC + 1 }
      else ∑ v, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * φ [v] st := by
  split
  · rename_i h
    exact Impl.callExp_some (by simp only [replayImpl, h, ↓reduceIte]) rfl φ
  · rename_i h
    rw [Impl.callExp_map (p := uniformPMF w) (A := fun v => [v]) (G := fun _ => st)
      (by simp [replayImpl, h]), uniformPMF_expect]
    simp

/-- One hash call of run 2's oracle: replayed before the fork point, then fresh. -/
theorem replayImpl_callExp_hash (k : ℕ) (x : List (Word w)) (st : ReplaySt w)
    (φ : List (Word w) → ReplaySt w → ℝ≥0∞) :
    replayImpl.callExp (advSpec k) .hash x st φ =
      if st.iH + 1 < st.answers.length then
        φ [st.answers.getD st.iH 0] { st with iH := st.iH + 1 }
      else ∑ v, ((2 ^ w : ℕ) : ℝ≥0∞)⁻¹ * φ [v] st := by
  split
  · rename_i h
    exact Impl.callExp_some (by simp only [replayImpl, h, ↓reduceIte]) rfl φ
  · rename_i h
    rw [Impl.callExp_map (p := uniformPMF w) (A := fun v => [v]) (G := fun _ => st)
      (by simp [replayImpl, h]), uniformPMF_expect]
    simp

/-- **The fork answer is fresh.** On the toy adversary, against the uniform tape, the
extractor's two outputs (`H(c) ⊕ H(input)` from run 1, saved in register `10`, and from run
2, in register `0`) agree with probability exactly `2^-8`: the coin and the first two hash
answers are replayed, the fork query (the input, hashed last) gets a fresh word, and two
independent uniform words collide with probability `2^-8`. An extractor that runs the
adversary once and copies its output makes this probability one (`noForkE_toyA_agree`), so
no such extractor has `forkE`'s law. From `forkE_dist` and the one-call laws of `logIdeal`
and `replayImpl`. -/
theorem toyA_fork_collision (C : CostModel) :
    wp tapeSpec uniformImpl C (forkE 4 2 8 toyA) (State.init 8) ()
      (fun r _ => ind (r.1.regs 10 = r.1.regs 0)) = ((2 ^ 8 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [forkE_dist C (k := 1) (by norm_num) (by norm_num) (by decide) (by decide)
    (fun b _ => rfl) (fun v s => ind (v = s.regs 0))
    (fun v s s' h => by simp only; rw [h.1 0 (by simp [Footprint.above])])]
  -- Staged: one `simp only` with all of these lemmas takes about 20s, the stages about 4s.
  simp only [toyA, wp]
  simp only [wpT_seq]
  simp only [seqOut]
  simp only [wpT_bin, wpT_coin, wpT_hash]
  simp only [logIdeal_callExp, replayImpl_callExp_coin, replayImpl_callExp_hash]
  simp only [List.length_nil, Nat.ofNat_pos, ↓reduceIte, Nat.reducePow, Nat.cast_ofNat,
    List.nil_append, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, List.length_cons, zero_add, Nat.one_lt_ofNat, List.cons_append,
    Nat.reduceAdd, Nat.reduceLT, replayOf, BitVec.ofNat_eq_ofNat, List.headD_eq_head?_getD,
    Function.update_idem, List.map_cons, List.head?_cons, Option.getD_some, List.map_nil,
    Order.lt_one_iff, Nat.lt_add_one, lt_self_iff_false, setRegs_cons, setRegs_nil_right,
    BinOp.eval, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, regs_setReg_ne, regs_setReg_self,
    List.getD_eq_getElem?_getD, getElem?_pos, List.getElem_cons_zero, List.getElem_cons_succ,
    BitVec.xor_right_inj, Finset.sum_const, Finset.card_univ, Word.card, nsmul_eq_mul]
  have hsum : ∀ x : Word 8, ∑ y : Word 8, (256 : ℝ≥0∞)⁻¹ * ind (x = y) = 256⁻¹ := fun x => by
    simp [ind]
  have hone : ∑ _x : Word 8, (256 : ℝ≥0∞)⁻¹ = 1 := by simpa using Word.sum_uniform (w := 8)
  have h256 : (256 : ℝ≥0∞) * 256⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  simp only [hsum]
  rw [← Finset.sum_mul, hone, one_mul, ← mul_assoc, h256, one_mul, ← mul_assoc, h256, one_mul,
    ← mul_assoc, h256, one_mul]

/-- A non-rewinding "extractor": the same setup and logged run, and the output copied into
the first-output register. Its run-level facts are those of `forkE_forks` (take
`τ₂ := τ₁`); its law is not `forkE`'s. -/
def noForkE (nR nB TA : ℕ) (A : Stmt AdvIdx w) : Stmt TapeOp w :=
  setupF nR nB TA ;; A.subst (logH nR nB) ;; .mov (nR + 6) 0

/-- **The separation.** On the toy adversary the non-rewinding extractor's two registers
agree with probability one, against `forkE`'s `2^-8` (`toyA_fork_collision`). -/
theorem noForkE_toyA_agree (C : CostModel) :
    wp tapeSpec uniformImpl C (noForkE 4 2 8 toyA) (State.init 8) ()
      (fun r _ => ind (r.1.regs 10 = r.1.regs 0)) = 1 := by
  obtain ⟨s₁, t₀, d₀, p₀, e₀, -, -, hI₁, -, hL₁, hag₁⟩ := setupF_exec C 4 2 8 (State.init 8)
  unfold noForkE
  refine (wp_seq_of_exec_nil e₀ () (fun s' _ => ind (s'.regs 10 = s'.regs 0))).trans ?_
  rw [wp_seq]
  simp only [seqOut]
  have hcp := (logH_implements C 4 2 8 1 (by norm_num) (State.init 8)).coupled (c := toyA)
    (by decide) (by decide) hag₁.symm (hI₁ (by norm_num)) ()
  have key := hcp.eq (f := fun x => wp tapeSpec uniformImpl C (.mov (4 + 6) 0) x.1.1 x.2
      (fun r _ => ind (r.1.regs 10 = r.1.regs 0))) (g := fun _ => 1) (by
    rintro ⟨⟨s', _, _, _⟩, ⟨⟩⟩ y -
    rw [wp_of_exec_nil (r := (_, _, _, _)) Exec.mov]
    simp [ind])
  simp only at key
  rw [key]
  simp only [hL₁, toyA, wpT_seq, wpT_bin, wpT_coin, wpT_hash, logIdeal_callExp]
  simp
  have h256 : (256 : ℝ≥0∞) * 256⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  rw [h256, mul_one, h256, mul_one, h256, mul_one, h256]

end CaliperExamples.Rewind
