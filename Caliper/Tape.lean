import Caliper.Core

/-!
# The tape oracle and query-free code

The random tape is one oracle interface (`TapeOp`, `tapeSpec`, `Stmt.rand`, in `Core.lean`).
This module holds what remains of the old tape machinery once the tape cursor has left the
machine state:

* **Fixed tapes are deterministic implementations.** `tapeD tape` answers the tape oracle
  with `tape pos` and advances its hidden cursor `pos`. Replaying a transcript moves the
  cursor by exactly the number of draws (`replay_tapeD_cursor`), and a replay only
  depends on the tape words it read (`replay_tapeD_withTape`, the old `Exec.withTape`).
* **The tape draw as a rule.** `Exec.rand`: one draw from any interface giving the tape
  oracle arity `0 → 1`; `run_rand`: the interpreter's draw against `tapeD`.
* **Query-free code is oracle-independent.** Its runs have the empty transcript
  (`Exec.transcript_nil_of_queryFree`, in `Core.lean`), so they are runs against every
  interface (`Exec.respec_of_queryFree`), after any renaming (`Exec.mapO_of_queryFree`),
  and against every implementation with the hidden state untouched
  (`run_of_queryFree`). This replaces `RandomFree` and `withTape_of_randomFree`.
-/

namespace Caliper

variable {ι κ : Type} {w : ℕ} {S : OSpec ι} {C : CostModel}

/-! ## Fixed tapes -/

/-- An immutable, infinite word tape, the coin sequence of a fixed-tape run. -/
abbrev RandomTape (w : ℕ) := ℕ → Word w

/-- A fixed tape for deterministic examples. -/
def RandomTape.zero {w : ℕ} : RandomTape w := fun _ => 0

/-- A fixed tape as a deterministic implementation of the tape oracle: the hidden state is
the cursor, each draw answers the word under it and advances it. -/
def tapeD (tape : RandomTape w) : DImpl TapeOp ℕ w := fun _ _ pos => some ([tape pos], pos + 1)

@[simp] theorem tapeD_apply (tape : RandomTape w) (o : TapeOp) (x : List (Word w)) (pos : ℕ) :
    tapeD tape o x pos = some ([tape pos], pos + 1) := rfl

/-- The tape oracle of `TapeOp` is its only oracle. -/
@[simp] theorem hasTape_tapeOp : (HasTape.tape : TapeOp) = .rand := rfl

/-- Replaying one more draw: the recorded answer must be the word under the cursor. -/
theorem replay_tapeD_cons (tape : RandomTape w) (pos : ℕ) (q : Query TapeOp w)
    (τ : Transcript TapeOp w) :
    (tapeD tape).replay pos (q :: τ) =
      if [tape pos] = q.ans then (tapeD tape).replay (pos + 1) τ else none := rfl

/-- A replay moves the cursor by exactly the number of draws: the old `tapePos`
bookkeeping, now a fact about the implementation. -/
theorem replay_tapeD_cursor {tape : RandomTape w} {pos pos' : ℕ} {τ : Transcript TapeOp w}
    (h : (tapeD tape).replay pos τ = some pos') : pos' = pos + τ.length := by
  induction τ generalizing pos with
  | nil => cases h; rfl
  | cons q τ ih =>
    rw [replay_tapeD_cons] at h
    split at h
    · have := ih h
      simp only [List.length_cons]
      omega
    · cases h

/-- The cursor never moves backwards. -/
theorem replay_tapeD_mono {tape : RandomTape w} {pos pos' : ℕ} {τ : Transcript TapeOp w}
    (h : (tapeD tape).replay pos τ = some pos') : pos ≤ pos' := by
  rw [replay_tapeD_cursor h]; omega

/-- A replay reads exactly the tape words under the cursor: the `i`-th recorded answer is
the word at `pos + i`. -/
theorem replay_tapeD_ans {tape : RandomTape w} {pos pos' : ℕ} {τ : Transcript TapeOp w}
    (h : (tapeD tape).replay pos τ = some pos') (i : ℕ) (hi : i < τ.length) :
    τ[i].ans = [tape (pos + i)] := by
  induction τ generalizing pos i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons q τ ih =>
    rw [replay_tapeD_cons] at h
    split at h
    · rename_i hq
      cases i with
      | zero => simpa using hq.symm
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [ih h i (by simpa using hi)]
        congr 2
        omega
    · cases h

/-- **Only the words read matter** (the old `Exec.withTape`): a replay against `tape` is a
replay against any tape agreeing with it on the cursor range it consumed. Since `Exec`
mentions no implementation, an execution certified against one tape is certified against
the other. -/
theorem replay_tapeD_withTape {tape : RandomTape w} {pos pos' : ℕ} {τ : Transcript TapeOp w}
    (h : (tapeD tape).replay pos τ = some pos') (other : RandomTape w)
    (agree : ∀ i, pos ≤ i → i < pos' → other i = tape i) :
    (tapeD other).replay pos τ = some pos' := by
  induction τ generalizing pos with
  | nil => exact h
  | cons q τ ih =>
    have hc := replay_tapeD_cursor h
    rw [replay_tapeD_cons] at h ⊢
    split at h
    · rename_i hq
      have hv : other pos = tape pos := agree pos le_rfl (by simp at hc; omega)
      rw [hv]
      simp only [hq, ↓reduceIte]
      exact ih h fun i hlo hhi => agree i (by omega) hhi
    · cases h

/-! ## The tape draw -/

/-- One draw from a tape oracle of arity `0 → 1`: any answer word `v` lands in `d`, at
time `1`, memory-neutral. -/
theorem Exec.rand [HasTape ι] (hd : S.dom HasTape.tape = 0) (hc : S.cod HasTape.tape = 1)
    {d : Reg} {s : State w} (v : Word w) :
    Exec S C (Stmt.rand d) s [⟨HasTape.tape, [], [v]⟩] (s.setReg d v) 1 0 0 :=
  .query (by simp [hd]) (by simp [hc]) (List.nodup_singleton d) (by simp [hc])

/-- Inversion of a draw: the run received one word and wrote it into `d`. -/
theorem Exec.rand_iff [HasTape ι] (hd : S.dom HasTape.tape = 0)
    (hc : S.cod HasTape.tape = 1) {d : Reg} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {dd p : ℤ} :
    Exec S C (Stmt.rand d) s τ s' t dd p ↔
      ∃ v, τ = [⟨HasTape.tape, [], [v]⟩] ∧ s' = s.setReg d v ∧ t = 1 ∧ dd = 0 ∧ p = 0 := by
  constructor
  · intro h
    obtain ⟨-, -, -, ans, hl, rfl, rfl, rfl, rfl, rfl⟩ := Exec.query_iff.mp h
    rw [hc] at hl
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨v, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨v, rfl, rfl, rfl, rfl, rfl⟩
    exact Exec.rand hd hc v

/-- The interpreter's draw against a fixed tape. -/
theorem run_rand (tape : RandomTape w) (f : ℕ) (d : Reg) (s : State w) (pos : ℕ) :
    run tapeSpec C (tapeD tape) (f + 1) (Stmt.rand d) s pos =
      some (s.setReg d (tape pos), pos + 1, [⟨.rand, [], [tape pos]⟩], 1, 0, 0) := by
  simp [run_query]

/-! ## Query-free code -/

/-- A run of query-free code is a run against every interface, with the empty
transcript. -/
theorem Exec.respec_of_queryFree {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hc : c.QueryFree) (S' : OSpec ι) :
    Exec S' C c s [] s' t d p :=
  h.respec (h.transcript_nil_of_queryFree hc) S'

/-- A query-free run survives renaming the oracles, into any interface. -/
theorem Exec.mapO_of_queryFree {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hc : c.QueryFree) (e : ι → κ)
    (S' : OSpec κ) : Exec S' C (c.mapO e) s [] s' t d p :=
  (h.respec_of_queryFree hc (S'.comap e)).mapO e

/-- A run with the empty transcript survives renaming the oracles, into any interface. -/
theorem Exec.mapO_nil {c : Stmt ι w} {s s' : State w} {t : ℕ} {d p : ℤ}
    (h : Exec S C c s [] s' t d p) (e : ι → κ) (S' : OSpec κ) :
    Exec S' C (c.mapO e) s [] s' t d p :=
  (h.respec rfl (S'.comap e)).mapO e

/-- A run of a renamed program with the empty transcript is a run of the original. -/
theorem Exec.of_mapO_nil {S' : OSpec κ} {c : Stmt ι w} {s s' : State w} {t : ℕ} {d p : ℤ}
    {e : ι → κ} (h : Exec S' C (c.mapO e) s [] s' t d p) (S : OSpec ι) :
    Exec S C c s [] s' t d p := by
  obtain ⟨τ, hτ, h'⟩ := Exec.of_mapO e h
  exact h'.respec (List.map_eq_nil_iff.mp hτ.symm) S

/-- Query-free code runs in the interpreter against any implementation, leaving its
hidden state untouched. -/
theorem run_of_queryFree {σ : Type} {H : DImpl ι σ w} {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hc : c.QueryFree) (st : σ) :
    ∃ f, run S C H f c s st = some (s', st, [], t, d, p) := by
  obtain rfl := h.transcript_nil_of_queryFree hc
  exact run_complete_nil h st

/-! ## Demos -/

/-- Two draws from the tape `i ↦ i + 7`: registers 7 and 8, the cursor ends at 2, two
calls recorded, time 2. -/
example : (run tapeSpec .unit (tapeD fun i => BitVec.ofNat 8 (i + 7)) 10
    (Stmt.rand 0 ;; Stmt.rand 1 : Stmt TapeOp 8) (State.init 8) 0).map
    (fun r => ((r.1.regs 0).toNat, (r.1.regs 1).toNat, r.2.1, r.2.2.1.length, r.2.2.2.1)) =
      some (7, 8, 2, 2, 2) := by decide

/-- `retryZero` over the tape oracle, on a tape with three ones before the first zero: the
cursor ends at 4, and the loop takes four draws plus four branch tests. -/
example : (run tapeSpec .unit (tapeD fun i => if i < 3 then 1 else 0) 20
    (.whileNZ (Stmt.rand 0) 0 .skip : Stmt TapeOp 1) (State.init 1) 0).map
    (fun r => ((r.1.regs 0).toNat, r.2.1, r.2.2.1.length, r.2.2.2.1)) =
      some (0, 4, 4, 8) := by decide

/-- An ill-shaped call faults in the interpreter, as it has no `Exec` derivation. -/
example : run tapeSpec .unit (tapeD (RandomTape.zero (w := 8))) 10
    (.query .rand [0, 1] [] : Stmt TapeOp 8) (State.init 8) 0 = none := by decide

end Caliper
