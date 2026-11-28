import CaliperOracle.Syntax

/-!
# The oracle machine: states, transcripts, `Exec`

The semantics layer of the oracle prototype (design of record `docs/design/oracles.md` §2).

`Exec S C c s τ s' t d p`: from `s`, statement `c` terminates in `s'`, spending `t` time
units with net live-memory change `d` and peak growth `p`, while its oracle calls are
exactly the transcript `τ` (port, argument words, answer words, in order).

* **Implementation-free.** The judgment is relational in the *answers*: it says what the
  program does under any answers, never what an oracle does. Oracle state lives in an
  implementation's hidden state, not in `State`, which is Caliper's state minus the tape
  cursor. For a fixed transcript the machine is deterministic (`Exec.deterministic`), and
  terminating transcripts are prefix-unique (`Exec.prefix_unique`); most strongly, a
  program is a deterministic oracle strategy (`Exec.coherent`).
* **Arity is semantics (G1).** The query rule demands `args.length = S.dom o`,
  `dsts.length = S.cod o`, `dsts.Nodup` and `ans.length = S.cod o`. A call with the wrong
  number of registers, a repeated destination, or an answer of the wrong length has *no
  derivation*: it faults, like an out-of-range `memLoad`. So one call to port `o` moves
  exactly `S.dom o + S.cod o` words (`Exec.query_arity`): a constant *per port*, fixed by
  the interface and the port named in the program text. It is a constant of the whole
  interface only when the interface has bounded arity (`OSpec.MaxArity`); the cost bound on
  oracle traffic is `Exec.words_le_time`: under `OCost.HonestFor S k` (part of
  `OCost.AdmissibleFor`) a run moves at most `k · time` words through the oracle
  interface.
* **Everything else is Caliper's.** Each non-query instruction has Caliper's rule, with
  the empty transcript; `seq` and `while_step` concatenate transcripts. The cost and memory
  metatheory (`peak_le_time`, `straight_time_eq`, the frame rules) carries over verbatim,
  a call being a memory-neutral straight-line instruction of price `C.query o`.
* **Renaming.** `Exec.mapO`/`Exec.of_mapO`: a renamed program's runs are exactly the
  renamed runs of the original, against the restricted interface and repriced table.
-/

namespace Caliper.Oracle

open Caliper (Reg BufId Word UnOp BinOp CostModel)

variable {ι κ : Type} {w : ℕ}

/-! ## Machine state -/

/-- Caliper's machine state without the tape cursor: the cursor, like every other piece of
oracle state, is hidden state of an implementation. -/
structure State (w : ℕ) where
  regs : Reg → Word w
  bufs : BufId → Array (Word w)
  /-- Reserved capacity in words; live memory is the sum of capacities. -/
  caps : BufId → ℕ

/-- The initial state: all registers zero, all buffers empty and unallocated. -/
def State.init (w : ℕ) : State w where
  regs _ := 0
  bufs _ := #[]
  caps _ := 0

def State.setReg (s : State w) (d : Reg) (v : Word w) : State w :=
  { s with regs := fun r => if r = d then v else s.regs r }

/-- Write answer words into destination registers, left to right, stopping at the shorter
list. `Exec.query` only ever uses it with `dsts.Nodup` and equal lengths, where it is
unambiguous (`regs_setRegs_of_nodup`). -/
def State.setRegs : State w → List Reg → List (Word w) → State w
  | s, d :: ds, v :: vs => (s.setReg d v).setRegs ds vs
  | s, _, _ => s

/-- Update the filled contents of `b` (capacity unchanged). -/
def State.setBuf (s : State w) (b : BufId) (a : Array (Word w)) : State w :=
  { s with bufs := fun b' => if b' = b then a else s.bufs b' }

/-- Reserve capacity `n` for `b`, dropping its old contents and capacity. -/
def State.allocBuf (s : State w) (b : BufId) (n : ℕ) : State w :=
  { s with bufs := fun b' => if b' = b then #[] else s.bufs b',
           caps := fun b' => if b' = b then n else s.caps b' }

@[simp] theorem regs_setReg_self (s : State w) (d : Reg) (v : Word w) :
    (s.setReg d v).regs d = v := by simp [State.setReg]

@[simp] theorem regs_setReg_ne (s : State w) {d r : Reg} (v : Word w) (h : r ≠ d) :
    (s.setReg d v).regs r = s.regs r := by simp [State.setReg, h]

@[simp] theorem bufs_setReg (s : State w) (d : Reg) (v : Word w) :
    (s.setReg d v).bufs = s.bufs := rfl

@[simp] theorem caps_setReg (s : State w) (d : Reg) (v : Word w) :
    (s.setReg d v).caps = s.caps := rfl

@[simp] theorem bufs_setBuf_self (s : State w) (b : BufId) (a : Array (Word w)) :
    (s.setBuf b a).bufs b = a := by simp [State.setBuf]

@[simp] theorem bufs_setBuf_ne (s : State w) {b b' : BufId} (a : Array (Word w))
    (h : b' ≠ b) : (s.setBuf b a).bufs b' = s.bufs b' := by simp [State.setBuf, h]

@[simp] theorem regs_setBuf (s : State w) (b : BufId) (a : Array (Word w)) :
    (s.setBuf b a).regs = s.regs := rfl

@[simp] theorem caps_setBuf (s : State w) (b : BufId) (a : Array (Word w)) :
    (s.setBuf b a).caps = s.caps := rfl

@[simp] theorem regs_allocBuf (s : State w) (b : BufId) (n : ℕ) :
    (s.allocBuf b n).regs = s.regs := rfl

@[simp] theorem bufs_allocBuf_self (s : State w) (b : BufId) (n : ℕ) :
    (s.allocBuf b n).bufs b = #[] := by simp [State.allocBuf]

@[simp] theorem bufs_allocBuf_ne (s : State w) {b b' : BufId} (n : ℕ)
    (h : b' ≠ b) : (s.allocBuf b n).bufs b' = s.bufs b' := by simp [State.allocBuf, h]

@[simp] theorem caps_allocBuf_self (s : State w) (b : BufId) (n : ℕ) :
    (s.allocBuf b n).caps b = n := by simp [State.allocBuf]

@[simp] theorem caps_allocBuf_ne (s : State w) {b b' : BufId} (n : ℕ)
    (h : b' ≠ b) : (s.allocBuf b n).caps b' = s.caps b' := by simp [State.allocBuf, h]

@[simp] theorem setRegs_nil_left (s : State w) (vs : List (Word w)) : s.setRegs [] vs = s := by
  cases vs <;> rfl

@[simp] theorem setRegs_nil_right (s : State w) (ds : List Reg) : s.setRegs ds [] = s := by
  cases ds <;> rfl

@[simp] theorem setRegs_cons (s : State w) (d : Reg) (ds : List Reg) (v : Word w)
    (vs : List (Word w)) : s.setRegs (d :: ds) (v :: vs) = (s.setReg d v).setRegs ds vs := rfl

@[simp] theorem bufs_setRegs (s : State w) (ds : List Reg) (vs : List (Word w)) :
    (s.setRegs ds vs).bufs = s.bufs := by
  induction ds generalizing s vs with
  | nil => simp
  | cons d ds ih => cases vs <;> simp [ih]

@[simp] theorem caps_setRegs (s : State w) (ds : List Reg) (vs : List (Word w)) :
    (s.setRegs ds vs).caps = s.caps := by
  induction ds generalizing s vs with
  | nil => simp
  | cons d ds ih => cases vs <;> simp [ih]

/-- A register outside the destinations keeps its value. -/
theorem regs_setRegs_of_not_mem (s : State w) {ds : List Reg} (vs : List (Word w)) {r : Reg}
    (h : r ∉ ds) : (s.setRegs ds vs).regs r = s.regs r := by
  induction ds generalizing s vs with
  | nil => simp
  | cons d ds ih =>
    simp only [List.mem_cons, not_or] at h
    cases vs with
    | nil => simp
    | cons v vs => rw [setRegs_cons, ih _ _ h.2, regs_setReg_ne _ _ h.1]

/-- With distinct destinations, the `i`-th destination receives the `i`-th answer word. -/
theorem regs_setRegs_of_nodup (s : State w) {ds : List Reg} {vs : List (Word w)}
    (hn : ds.Nodup) (hl : ds.length = vs.length) (i : ℕ) (hi : i < ds.length) :
    (s.setRegs ds vs).regs ds[i] = vs[i]'(hl ▸ hi) := by
  induction ds generalizing s vs i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.nodup_cons] at hn
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [setRegs_cons]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [regs_setRegs_of_not_mem _ _ hn.1, regs_setReg_self]
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact ih _ hn.2 hl i (by simpa using hi)

/-! ## Transcripts -/

/-- One oracle interaction: the port, the words sent, the words received. -/
structure Query (ι : Type) (w : ℕ) where
  o : ι
  arg : List (Word w)
  ans : List (Word w)
deriving DecidableEq, Repr

/-- The oracle interactions of a run, in order. -/
abbrev Transcript (ι : Type) (w : ℕ) := List (Query ι w)

/-- Rename the port of an interaction. -/
def Query.map (e : ι → κ) (q : Query ι w) : Query κ w := ⟨e q.o, q.arg, q.ans⟩

@[simp] theorem Query.map_o (e : ι → κ) (q : Query ι w) : (q.map e).o = e q.o := rfl
@[simp] theorem Query.map_arg (e : ι → κ) (q : Query ι w) : (q.map e).arg = q.arg := rfl
@[simp] theorem Query.map_ans (e : ι → κ) (q : Query ι w) : (q.map e).ans = q.ans := rfl

theorem Query.map_injective {e : ι → κ} (he : Function.Injective e) :
    Function.Injective (Query.map (w := w) e) := by
  rintro ⟨o, x, a⟩ ⟨o', x', a'⟩ h
  simp only [Query.map, Query.mk.injEq] at h
  obtain ⟨h1, rfl, rfl⟩ := h
  rw [he h1]

/-- The result of a terminating run: final state, time, net and peak memory. -/
abbrev Outcome (w : ℕ) := State w × ℕ × ℤ × ℤ

/-! ## Semantics -/

/-- Big-step semantics against the interface `S`, priced by `C`, indexed by the
transcript of oracle interactions. Every rule other than `query`, `seq` and the loop rules
is `Caliper.Exec`'s rule with the empty transcript. Out-of-range `memLoad`/`memStore`, a
`memPush` without capacity, and an ill-shaped call have no rule, so a derivation witnesses
memory safety and arity discipline. -/
inductive Exec (S : OSpec ι) (C : OCost ι) :
    Stmt ι w → State w → Transcript ι w → State w → ℕ → ℤ → ℤ → Prop where
  | skip {s} : Exec S C .skip s [] s 0 0 0
  | seq {c₁ c₂ s s₁ s₂ τ₁ τ₂ t₁ d₁ p₁ t₂ d₂ p₂} :
      Exec S C c₁ s τ₁ s₁ t₁ d₁ p₁ → Exec S C c₂ s₁ τ₂ s₂ t₂ d₂ p₂ →
      Exec S C (.seq c₁ c₂) s (τ₁ ++ τ₂) s₂ (t₁ + t₂) (d₁ + d₂) (max p₁ (d₁ + p₂))
  | imm {d v s} : Exec S C (.imm d v) s [] (s.setReg d v) C.imm 0 0
  /-- One call. The answer `ans` is arbitrary except for its length: the judgment ranges
  over every answer, the implementation decides which are likely. The four premises are
  the arity discipline (G1); without them a call has no derivation. -/
  | query {o dsts args s ans}
      (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
      (hans : ans.length = S.cod o) :
      Exec S C (.query o dsts args) s [⟨o, args.map s.regs, ans⟩] (s.setRegs dsts ans)
        (C.query o) 0 0
  | mov {d a s} : Exec S C (.mov d a) s [] (s.setReg d (s.regs a)) C.mov 0 0
  | un {op d a s} :
      Exec S C (.un op d a) s [] (s.setReg d (op.eval (s.regs a))) (C.un op) 0 0
  | bin {op d a b s} :
      Exec S C (.bin op d a b) s [] (s.setReg d (op.eval (s.regs a) (s.regs b)))
        (C.bin op) 0 0
  | memAlloc {b n s} :
      Exec S C (.memAlloc b n) s [] (s.allocBuf b (s.regs n).toNat)
        (C.memAlloc + (s.regs n).toNat * C.allocPerWord)
        (((s.regs n).toNat : ℤ) - (s.caps b : ℤ))
        (max (((s.regs n).toNat : ℤ) - (s.caps b : ℤ)) 0)
  | memAllocI {b n s} :
      Exec S C (.memAllocI b n) s [] (s.allocBuf b n)
        (C.memAlloc + n * C.allocPerWord)
        ((n : ℤ) - (s.caps b : ℤ))
        (max ((n : ℤ) - (s.caps b : ℤ)) 0)
  | memFree {b s} :
      Exec S C (.memFree b) s [] (s.allocBuf b 0) C.memFree (-(s.caps b : ℤ)) 0
  | memLen {d b s} :
      Exec S C (.memLen d b) s [] (s.setReg d (BitVec.ofNat w (s.bufs b).size)) C.memLen 0 0
  | memLoad {d b i s} (h : (s.regs i).toNat < (s.bufs b).size) :
      Exec S C (.memLoad d b i) s [] (s.setReg d (s.bufs b)[(s.regs i).toNat]) C.memLoad 0 0
  | memStore {b i src s} (h : (s.regs i).toNat < (s.bufs b).size) :
      Exec S C (.memStore b i src) s []
        (s.setBuf b ((s.bufs b).set (s.regs i).toNat (s.regs src) h)) C.memStore 0 0
  | memPush {b src s} (h : (s.bufs b).size < s.caps b) :
      Exec S C (.memPush b src) s [] (s.setBuf b ((s.bufs b).push (s.regs src)))
        C.memPush 0 0
  | memPop {b s} :
      Exec S C (.memPop b) s [] (s.setBuf b (s.bufs b).pop) C.memPop 0 0
  | ifNZ_true {c thn els s τ s' t d p} (h : s.regs c ≠ 0) :
      Exec S C thn s τ s' t d p → Exec S C (.ifNZ c thn els) s τ s' (C.branch + t) d p
  | ifNZ_false {c thn els s τ s' t d p} (h : s.regs c = 0) :
      Exec S C els s τ s' t d p → Exec S C (.ifNZ c thn els) s τ s' (C.branch + t) d p
  | while_done {g c b s s₁ τg tg dg pg} :
      Exec S C g s τg s₁ tg dg pg → s₁.regs c = 0 →
      Exec S C (.whileNZ g c b) s τg s₁ (tg + C.branch) dg pg
  | while_step {g c b s s₁ s₂ s₃ τg τb τl tg dg pg tb db pb tl dl pl} :
      Exec S C g s τg s₁ tg dg pg → s₁.regs c ≠ 0 → Exec S C b s₁ τb s₂ tb db pb →
      Exec S C (.whileNZ g c b) s₂ τl s₃ tl dl pl →
      Exec S C (.whileNZ g c b) s (τg ++ τb ++ τl) s₃ (tg + C.branch + tb + tl)
        (dg + db + dl) (max pg (dg + max pb (db + pl)))

variable {S : OSpec ι} {C : OCost ι}

/-! ## Determinism given the transcript -/

/-- **Prefix uniqueness.** Two terminating runs from the same start whose transcripts are
compatible up to some continuation are the same run. Taking `ρ₁ = ρ₂ = []` gives
determinism given the transcript; in general it is the unique decomposition of a
sequential transcript that the sequencing law of the probability layer rests on. -/
theorem Exec.prefix_unique {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂)
    {ρ₁ ρ₂ : Transcript ι w} (hρ : τ₁ ++ ρ₁ = τ₂ ++ ρ₂) :
    τ₁ = τ₂ ∧ s₁ = s₂ ∧ t₁ = t₂ ∧ d₁ = d₂ ∧ p₁ = p₂ := by
  induction h₁ generalizing τ₂ s₂ t₂ d₂ p₂ ρ₁ ρ₂ with
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih₁ h₁' hρ
      have hρ' := List.append_cancel_left hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih₂ h₂' hρ'
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | query =>
    cases h₂ with
    | query =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Query.mk.injEq] at hρ
      obtain ⟨⟨-, -, rfl⟩, -⟩ := hρ
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ifNZ_true h _ ih =>
    cases h₂ with
    | ifNZ_true _ h' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h' hρ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | ifNZ_false h' _ => exact absurd h' h
  | ifNZ_false h _ ih =>
    cases h₂ with
    | ifNZ_true h' _ => exact absurd h h'
    | ifNZ_false _ h' =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h' hρ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | while_done _ hz ihg =>
    cases h₂ with
    | while_done hg' _ =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihg hg' hρ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | while_step hg' hnz' _ _ =>
      simp only [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := ihg hg' hρ; exact absurd hz hnz'
  | while_step _ hnz _ _ ihg ihb ihl =>
    cases h₂ with
    | while_done hg' hz' =>
      simp only [List.append_assoc] at hρ
      obtain ⟨-, rfl, -⟩ := ihg hg' hρ; exact absurd hz' hnz
    | while_step hg' _ hb' hl' =>
      simp only [List.append_assoc] at hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihg hg' hρ
      have hρ₁ := List.append_cancel_left hρ
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihb hb' hρ₁
      have hρ₂ := List.append_cancel_left hρ₁
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ihl hl' hρ₂
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases h₂; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Deterministic given the transcript: a statement and a transcript determine the final
state and all three costs. -/
theorem Exec.deterministic {c : Stmt ι w} {s s₁ s₂ : State w} {τ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ s₂ t₂ d₂ p₂) :
    s₁ = s₂ ∧ t₁ = t₂ ∧ d₁ = d₂ ∧ p₁ = p₂ :=
  (h₁.prefix_unique h₂ (ρ₁ := []) (ρ₂ := []) rfl).2

/-! ### Coherence: a program is a deterministic oracle strategy -/

/-- After any common prefix, two runs have either both stopped (with equal outcomes) or
both continue by asking the *same* question (answers may differ). -/
def Coh {X : Type} (τ₁ : Transcript ι w) (x₁ : X) (τ₂ : Transcript ι w) (x₂ : X) : Prop :=
  ∀ pre ρ₁ ρ₂, τ₁ = pre ++ ρ₁ → τ₂ = pre ++ ρ₂ →
    (ρ₁ = [] ∧ ρ₂ = [] ∧ x₁ = x₂) ∨
    (∃ q₁ q₂ ρ₁' ρ₂', ρ₁ = q₁ :: ρ₁' ∧ ρ₂ = q₂ :: ρ₂' ∧ q₁.o = q₂.o ∧ q₁.arg = q₂.arg)

theorem Coh.mono {X Y : Type} {τ₁ τ₂ : Transcript ι w} {x₁ x₂ : X} {y₁ y₂ : Y}
    (h : Coh τ₁ x₁ τ₂ x₂) (hxy : x₁ = x₂ → y₁ = y₂) : Coh τ₁ y₁ τ₂ y₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  rcases h pre ρ₁ ρ₂ e₁ e₂ with ⟨h1, h2, h3⟩ | h
  · exact Or.inl ⟨h1, h2, hxy h3⟩
  · exact Or.inr h

theorem Coh_nil {X : Type} {x₁ x₂ : X} (h : x₁ = x₂) :
    Coh (ι := ι) (w := w) [] x₁ [] x₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp e₁.symm
  obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp e₂.symm
  exact Or.inl ⟨rfl, rfl, h⟩

theorem Coh_single {X : Type} {q₁ q₂ : Query ι w} {x₁ x₂ : X} (ho : q₁.o = q₂.o)
    (ha : q₁.arg = q₂.arg) (h : q₁ = q₂ → x₁ = x₂) : Coh [q₁] x₁ [q₂] x₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  rcases List.append_eq_singleton_iff.mp e₁.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [List.nil_append] at e₂
    subst e₂
    exact Or.inr ⟨q₁, q₂, [], [], rfl, rfl, ho, ha⟩
  · rcases List.append_eq_singleton_iff.mp e₂.symm with ⟨h1, -⟩ | ⟨h1, rfl⟩
    · cases h1
    · simp only [List.cons.injEq, and_true] at h1
      exact Or.inl ⟨rfl, rfl, h h1⟩

theorem Coh_cons {X : Type} {q : Query ι w} {τ₁ τ₂ : Transcript ι w} {x₁ x₂ : X}
    (h : Coh (q :: τ₁) x₁ (q :: τ₂) x₂) : Coh τ₁ x₁ τ₂ x₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  exact h (q :: pre) ρ₁ ρ₂ (by rw [e₁]; rfl) (by rw [e₂]; rfl)

/-- Coherence composes along concatenation: the second halves only need to be coherent
when the first halves ended in the same place. -/
theorem Coh_append {X Z : Type} {α₁ α₂ β₁ β₂ : Transcript ι w} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hα : Coh α₁ x₁ α₂ x₂) (hβ : x₁ = x₂ → Coh β₁ z₁ β₂ z₂) :
    Coh (α₁ ++ β₁) z₁ (α₂ ++ β₂) z₂ := by
  intro pre ρ₁ ρ₂ e₁ e₂
  rcases List.append_eq_append_iff.mp e₁.symm with ⟨as₁, hα₁, hρ₁⟩ | ⟨bs₁, hp₁, hβ₁⟩ <;>
  rcases List.append_eq_append_iff.mp e₂.symm with ⟨as₂, hα₂, hρ₂⟩ | ⟨bs₂, hp₂, hβ₂⟩
  · -- the split point lies inside both first halves
    rcases hα pre as₁ as₂ hα₁ hα₂ with ⟨rfl, rfl, hx⟩ | ⟨q₁, q₂, r₁, r₂, rfl, rfl, ho, ha⟩
    · simp only [List.nil_append] at hρ₁ hρ₂
      subst hρ₁ hρ₂
      exact hβ hx [] _ _ rfl rfl
    · exact Or.inr ⟨q₁, q₂, r₁ ++ β₁, r₂ ++ β₂, hρ₁, hρ₂, ho, ha⟩
  · rcases hα α₂ (bs₂ ++ as₁) [] (by rw [hα₁, hp₂, List.append_assoc]) (by simp) with
      ⟨h0, -, hx⟩ | ⟨_, _, _, _, -, h0, -⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0
      simp only [List.nil_append] at hρ₁ hβ₂
      subst hρ₁ hβ₂
      exact hβ hx [] _ _ rfl rfl
    · cases h0
  · rcases hα α₁ [] (bs₁ ++ as₂) (by simp) (by rw [hα₂, hp₁, List.append_assoc]) with
      ⟨-, h0, hx⟩ | ⟨_, _, _, _, h0, -, -⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h0
      simp only [List.nil_append] at hρ₂ hβ₁
      subst hρ₂ hβ₁
      exact hβ hx [] _ _ rfl rfl
    · cases h0
  · rw [hp₁] at hp₂
    rcases List.append_eq_append_iff.mp hp₂ with ⟨cs, hc, hb⟩ | ⟨cs, hc, hb⟩
    · rcases hα α₁ [] cs (by simp) hc with ⟨-, rfl, hx⟩ | ⟨_, _, _, _, h0, -, -⟩
      · simp only [List.append_nil, List.nil_append] at hc hb
        subst hb
        exact hβ hx bs₁ ρ₁ ρ₂ hβ₁ hβ₂
      · cases h0
    · rcases hα α₂ cs [] hc (by simp) with ⟨rfl, -, hx⟩ | ⟨_, _, _, _, -, h0, -⟩
      · simp only [List.append_nil, List.nil_append] at hc hb
        subst hb
        exact hβ hx bs₂ ρ₁ ρ₂ hβ₁ hβ₂
      · cases h0

theorem Coh_stop_left {X Z : Type} {α₁ α₂ β₂ : Transcript ι w} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hα : Coh α₁ x₁ α₂ x₂) (hne : x₁ = x₂ → False) : Coh α₁ z₁ (α₂ ++ β₂) z₂ := by
  have h := Coh_append (β₁ := []) (β₂ := β₂) (z₁ := z₁) (z₂ := z₂) hα
    (fun hx => (hne hx).elim)
  simpa using h

theorem Coh_stop_right {X Z : Type} {α₁ α₂ β₁ : Transcript ι w} {x₁ x₂ : X} {z₁ z₂ : Z}
    (hα : Coh α₁ x₁ α₂ x₂) (hne : x₁ = x₂ → False) : Coh (α₁ ++ β₁) z₁ α₂ z₂ := by
  have h := Coh_append (β₁ := β₁) (β₂ := []) (z₁ := z₁) (z₂ := z₂) hα
    (fun hx => (hne hx).elim)
  simpa using h

/-- **A program is a deterministic strategy**: after any common prefix of two runs from
the same state, either both have stopped with the same outcome, or both ask the same next
question. The strongest form of "deterministic given the transcript"; subsumes
`Exec.prefix_unique`. -/
theorem Exec.coherent {c : Stmt ι w} {s s₁ s₂ : State w} {τ₁ τ₂ : Transcript ι w}
    {t₁ t₂ : ℕ} {d₁ d₂ p₁ p₂ : ℤ}
    (h₁ : Exec S C c s τ₁ s₁ t₁ d₁ p₁) (h₂ : Exec S C c s τ₂ s₂ t₂ d₂ p₂) :
    Coh τ₁ (s₁, t₁, d₁, p₁) τ₂ (s₂, t₂, d₂, p₂) := by
  induction h₁ generalizing τ₂ s₂ t₂ d₂ p₂ with
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq h₁' h₂' =>
      refine Coh_append (ih₁ h₁') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      exact (ih₂ h₂').mono fun hy => by cases hy; rfl
  | query =>
    cases h₂ with
    | query =>
      refine Coh_single rfl rfl fun hq => ?_
      simp only [Query.mk.injEq] at hq
      rw [hq.2.2]
  | ifNZ_true h _ ih =>
    cases h₂ with
    | ifNZ_true _ h' => exact (ih h').mono fun hy => by cases hy; rfl
    | ifNZ_false h' _ => exact absurd h' h
  | ifNZ_false h _ ih =>
    cases h₂ with
    | ifNZ_true h' _ => exact absurd h h'
    | ifNZ_false _ h' => exact (ih h').mono fun hy => by cases hy; rfl
  | while_done _ hz ihg =>
    cases h₂ with
    | while_done hg' _ => exact (ihg hg').mono fun hy => by cases hy; rfl
    | while_step hg' hnz' _ _ =>
      rw [List.append_assoc]
      refine Coh_stop_left (ihg hg') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact hnz' hz
  | while_step _ hnz _ _ ihg ihb ihl =>
    cases h₂ with
    | while_done hg' hz' =>
      rw [List.append_assoc]
      refine Coh_stop_right (ihg hg') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, -⟩ := hx
      exact hnz hz'
    | while_step hg' _ hb' hl' =>
      rw [List.append_assoc, List.append_assoc]
      refine Coh_append (ihg hg') fun hx => ?_
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      refine Coh_append (ihb hb') fun hy => ?_
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hy
      exact (ihl hl').mono fun hz => by cases hz; rfl
  | _ => cases h₂; exact Coh_nil rfl

/-! ## Time is unobservable; transcripts and arities -/

/-- Programs cannot observe elapsed time (`Caliper.Exec.withCostModel`): changing every
price, port prices included, preserves termination, the final state, both memory costs,
*and the transcript*. -/
theorem Exec.withCostModel {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (C' : OCost ι) :
    ∃ t', Exec S C' c s τ s' t' d p := by
  induction h with
  | seq _ _ ih₁ ih₂ => obtain ⟨_, h₁⟩ := ih₁; obtain ⟨_, h₂⟩ := ih₂; exact ⟨_, .seq h₁ h₂⟩
  | query ha hd hn hans => exact ⟨_, .query ha hd hn hans⟩
  | ifNZ_true hn _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .ifNZ_true hn h⟩
  | ifNZ_false hz _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .ifNZ_false hz h⟩
  | while_done _ hz ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .while_done h hz⟩
  | while_step _ hn _ _ ihg ihb ihl =>
    obtain ⟨_, hg⟩ := ihg; obtain ⟨_, hb⟩ := ihb; obtain ⟨_, hl⟩ := ihl
    exact ⟨_, .while_step hg hn hb hl⟩
  | memLoad h => exact ⟨_, .memLoad h⟩
  | memStore h => exact ⟨_, .memStore h⟩
  | memPush h => exact ⟨_, .memPush h⟩
  | skip => exact ⟨_, .skip⟩
  | imm => exact ⟨_, .imm⟩
  | mov => exact ⟨_, .mov⟩
  | un => exact ⟨_, .un⟩
  | bin => exact ⟨_, .bin⟩
  | memAlloc => exact ⟨_, .memAlloc⟩
  | memAllocI => exact ⟨_, .memAllocI⟩
  | memFree => exact ⟨_, .memFree⟩
  | memLen => exact ⟨_, .memLen⟩
  | memPop => exact ⟨_, .memPop⟩

/-- Query-free code has the empty transcript. -/
theorem Exec.transcript_nil_of_queryFree {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hc : c.QueryFree) : τ = [] := by
  induction h <;> simp_all [Stmt.QueryFree, Stmt.UsesOnly]

/-- Every recorded call was well-shaped: it sent exactly `S.dom o` words and received
exactly `S.cod o`. So a run moves `∑ (dom + cod)` words through the oracle interface, a
quantity fixed by the interface and the number of calls. -/
theorem Exec.query_arity {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) :
    ∀ q ∈ τ, q.arg.length = S.dom q.o ∧ q.ans.length = S.cod q.o := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ih₁ q hq
    · exact ih₂ q hq
  | query ha _ _ hans =>
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact ⟨by simpa using ha, hans⟩
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih | while_done _ _ ih => exact ih
  | while_step _ _ _ _ ihg ihb ihl =>
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact ihg q hq
    · exact ihb q hq
    · exact ihl q hq
  | _ => intro q hq; simp at hq

/-- Every recorded call is at a port the program text uses. -/
theorem Exec.usesOnly {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {P : ι → Prop} (h : Exec S C c s τ s' t d p) (hc : c.UsesOnly P) :
    ∀ q ∈ τ, P q.o := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact ih₁ hc.1 q hq
    · exact ih₂ hc.2 q hq
  | query =>
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact hc
  | ifNZ_true _ _ ih => exact ih hc.1
  | ifNZ_false _ _ ih => exact ih hc.2
  | while_done _ _ ih => exact ih hc.1
  | while_step _ _ _ _ ihg ihb ihl =>
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact ihg hc.1 q hq
    · exact ihb hc.2 q hq
    · exact ihl hc q hq
  | _ => intro q hq; simp at hq

/-! ## Renaming ports -/

/-- A run against the restricted interface and repriced table is, renamed, a run of the
renamed program. -/
theorem Exec.mapO {S' : OSpec κ} {C' : OCost κ} (e : ι → κ) {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (h : Exec (S'.comap e) (C'.comap e) c s τ s' t d p) :
    Exec S' C' (c.mapO e) s (τ.map (Query.map e)) s' t d p := by
  induction h with
  | seq _ _ ih₁ ih₂ => rw [List.map_append]; exact .seq ih₁ ih₂
  | query ha hd hn hans => exact .query ha hd hn hans
  | ifNZ_true hn _ ih => exact .ifNZ_true hn ih
  | ifNZ_false hz _ ih => exact .ifNZ_false hz ih
  | while_done _ hz ih => exact .while_done ih hz
  | while_step _ hn _ _ ihg ihb ihl =>
    rw [List.map_append, List.map_append]; exact .while_step ihg hn ihb ihl
  | memLoad h => exact .memLoad h
  | memStore h => exact .memStore h
  | memPush h => exact .memPush h
  | skip => exact .skip
  | imm => exact .imm
  | mov => exact .mov
  | un => exact .un
  | bin => exact .bin
  | memAlloc => exact .memAlloc
  | memAllocI => exact .memAllocI
  | memFree => exact .memFree
  | memLen => exact .memLen
  | memPop => exact .memPop

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Every run of a renamed program is a renamed run of the original, against the
restricted interface and repriced table. -/
theorem Exec.of_mapO {S' : OSpec κ} {C' : OCost κ} (e : ι → κ) {c : Stmt ι w}
    {s s' : State w} {τ' : Transcript κ w} {t : ℕ} {d p : ℤ}
    (h : Exec S' C' (c.mapO e) s τ' s' t d p) :
    ∃ τ, τ' = τ.map (Query.map e) ∧ Exec (S'.comap e) (C'.comap e) c s τ s' t d p := by
  generalize hc : c.mapO e = c' at h
  induction h generalizing c with
  | seq _ _ ih₁ ih₂ =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.seq.injEq] at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨τ₁, rfl, e₁⟩ := ih₁ h1
    obtain ⟨τ₂, rfl, e₂⟩ := ih₂ h2
    exact ⟨τ₁ ++ τ₂, by simp, .seq e₁ e₂⟩
  | query ha hd hn hans =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.query.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ := hc
    exact ⟨[_], rfl, .query ha hd hn hans⟩
  | ifNZ_true hn _ ih =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.ifNZ.injEq] at hc
    obtain ⟨rfl, h1, -⟩ := hc
    obtain ⟨τ, rfl, e₁⟩ := ih h1
    exact ⟨τ, rfl, .ifNZ_true hn e₁⟩
  | ifNZ_false hz _ ih =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.ifNZ.injEq] at hc
    obtain ⟨rfl, -, h2⟩ := hc
    obtain ⟨τ, rfl, e₁⟩ := ih h2
    exact ⟨τ, rfl, .ifNZ_false hz e₁⟩
  | while_done _ hz ih =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq, Stmt.whileNZ.injEq] at hc
    obtain ⟨h1, rfl, -⟩ := hc
    obtain ⟨τ, rfl, e₁⟩ := ih h1
    exact ⟨τ, rfl, .while_done e₁ hz⟩
  | while_step _ hn _ _ ihg ihb ihl =>
    cases c with
    | whileNZ g cc b =>
      simp only [Stmt.mapO, Stmt.whileNZ.injEq] at hc
      obtain ⟨h1, rfl, h3⟩ := hc
      obtain ⟨τg, rfl, eg⟩ := ihg h1
      obtain ⟨τb, rfl, eb⟩ := ihb h3
      obtain ⟨τl, rfl, el⟩ := ihl (c := .whileNZ g cc b) (by simp [Stmt.mapO, h1, h3])
      exact ⟨τg ++ τb ++ τl, by simp, .while_step eg hn eb el⟩
    | _ => simp [Stmt.mapO] at hc
  | _ =>
    cases c <;> simp only [Stmt.mapO, reduceCtorEq] at hc <;>
      (cases hc; exact ⟨[], rfl, by constructor <;> assumption⟩)

/-! ## Memory and time -/

/-- The peak never dips below the start level. -/
theorem Exec.peak_nonneg {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) : 0 ≤ p := by
  induction h <;> omega

/-- The net change is bounded by the peak. -/
theorem Exec.net_le_peak {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) : d ≤ p := by
  induction h <;> omega

/-- The induction core of `Exec.peak_le_time`: both memory indices bounded by the running
time in one induction. -/
theorem Exec.net_and_peak_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : 1 ≤ C.allocPerWord) :
    d ≤ (t : ℤ) ∧ p ≤ (t : ℤ) := by
  induction h with
  | @memAlloc b n s =>
    have := Nat.le_mul_of_pos_right (s.regs n).toNat (show 0 < C.allocPerWord by omega)
    constructor <;> push_cast <;> omega
  | @memAllocI b n s =>
    have := Nat.le_mul_of_pos_right n (show 0 < C.allocPerWord by omega)
    constructor <;> push_cast <;> omega
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂⟩ := ih₁; obtain ⟨h₃, h₄⟩ := ih₂
    constructor <;> push_cast <;> omega
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih =>
    obtain ⟨h₁, h₂⟩ := ih; constructor <;> push_cast <;> omega
  | while_done _ _ ihg =>
    obtain ⟨h₁, h₂⟩ := ihg; constructor <;> push_cast <;> omega
  | while_step _ _ _ _ ihg ihb ihl =>
    obtain ⟨h₁, h₂⟩ := ihg; obtain ⟨h₃, h₄⟩ := ihb; obtain ⟨h₅, h₆⟩ := ihl
    constructor <;> push_cast <;> omega
  | _ => constructor <;> omega

/-- Peak memory is bounded by running time, in any table charging at least one unit per
acquired word. Oracle calls acquire no machine memory, so the bound is unchanged by them. -/
theorem Exec.peak_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : 1 ≤ C.allocPerWord) : p ≤ (t : ℤ) :=
  (h.net_and_peak_le_time hC).2

/-- The net live-memory change is bounded by the running time as well. -/
theorem Exec.net_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : 1 ≤ C.allocPerWord) : d ≤ (t : ℤ) :=
  (h.net_and_peak_le_time hC).1

/-- `Exec.peak_le_time` under `OCost.Admissible`. -/
theorem Exec.peak_le_time_admissible {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : C.Admissible) : p ≤ (t : ℤ) :=
  h.peak_le_time hC.base.allocPerWord

/-- Each recorded call costs at least one unit under an admissible table: the running time
bounds the number of oracle calls. -/
theorem Exec.length_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hC : ∀ o, 1 ≤ C.query o) : τ.length ≤ t := by
  induction h with
  | seq _ _ ih₁ ih₂ => simp only [List.length_append]; omega
  | query => simpa using hC _
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih => omega
  | while_done _ _ ih => omega
  | while_step _ _ _ _ ihg ihb ihl => simp only [List.length_append]; omega
  | _ => simp

/-- The words a recorded call moved: arguments sent plus answers received. -/
def Query.words (q : Query ι w) : ℕ := q.arg.length + q.ans.length

/-- The words a transcript moved through the oracle interface. -/
def Transcript.words (τ : Transcript ι w) : ℕ := (τ.map Query.words).sum

/-- The total price of a transcript's calls under `C`. -/
def Transcript.price (C : OCost ι) (τ : Transcript ι w) : ℕ := (τ.map fun q => C.query q.o).sum

@[simp] theorem Transcript.words_nil : Transcript.words ([] : Transcript ι w) = 0 := rfl

@[simp] theorem Transcript.words_append (τ₁ τ₂ : Transcript ι w) :
    Transcript.words (τ₁ ++ τ₂) = τ₁.words + τ₂.words := by
  simp [Transcript.words]

@[simp] theorem Transcript.price_append (C : OCost ι) (τ₁ τ₂ : Transcript ι w) :
    Transcript.price C (τ₁ ++ τ₂) = τ₁.price C + τ₂.price C := by
  simp [Transcript.price]

/-- **The calls are paid for.** The prices of the recorded calls are part of the running
time: whatever else the program does, `time ≥ ∑ C.query o` over its transcript. -/
theorem Exec.price_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) : τ.price C ≤ t := by
  induction h with
  | seq _ _ ih₁ ih₂ => simp only [Transcript.price_append]; omega
  | query => simp [Transcript.price]
  | ifNZ_true _ _ ih | ifNZ_false _ _ ih => omega
  | while_done _ _ ih => omega
  | while_step _ _ _ _ ihg ihb ihl => simp only [Transcript.price_append]; omega
  | _ => simp [Transcript.price]

/-- A run's oracle traffic is fixed by the interface: `∑ (S.dom o + S.cod o)` over its
calls. -/
theorem Exec.words_eq {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) :
    τ.words = (τ.map fun q => S.dom q.o + S.cod q.o).sum := by
  unfold Transcript.words
  congr 1
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨h1, h2⟩ := h.query_arity q hq
  simp only [Query.words, h1, h2]

/-- **Cost honesty (G1, interface level).** Under a table honest for `S` at rate `k`
(`OCost.HonestFor`, part of `OCost.AdmissibleFor`), a run moves at most `k · time` words
through the oracle interface. Per-port admissibility alone does not give this: a port
family `n ↦ (n → 1)` at unit price moves `n + 1` words in one unit of time. -/
theorem Exec.words_le_time {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {k : ℕ} (h : Exec S C c s τ s' t d p) (hH : C.HonestFor S k) :
    τ.words ≤ k * t := by
  rw [h.words_eq]
  refine le_trans ?_ (Nat.mul_le_mul_left k h.price_le_time)
  unfold Transcript.price
  clear h
  induction τ with
  | nil => simp
  | cons q τ ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (hH q.o) ih

/-- Branch-free code runs in constant time: a function of the syntax alone, whatever the
state and whatever the oracle answers. -/
theorem Exec.straight_time_eq {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (hs : c.Straight) : t = c.staticTime C := by
  induction h with
  | seq _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) (ih₁ hs.1) (ih₂ hs.2)
  | memAlloc | ifNZ_true | ifNZ_false | while_done | while_step => exact hs.elim
  | _ => rfl

/-- Whenever `staticTime?` returns a number, it is the exact running time of every run. -/
theorem Exec.staticTime?_time_eq {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w}
    {t n : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p) (hn : c.staticTime? C = some n) :
    t = n := by
  obtain ⟨hs, rfl⟩ := Stmt.staticTime?_eq_some.mp hn
  exact h.straight_time_eq hs

/-- Loop-free code is bounded by its static time. -/
theorem Exec.time_le_staticTime_of_loopFree {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hl : c.LoopFree) : t ≤ c.staticTime C := by
  induction h with
  | seq _ _ ih₁ ih₂ => exact Nat.add_le_add (ih₁ hl.1) (ih₂ hl.2)
  | ifNZ_true _ _ ih =>
    exact Nat.add_le_add_left ((ih hl.1).trans (le_max_left _ _)) _
  | ifNZ_false _ _ ih =>
    exact Nat.add_le_add_left ((ih hl.2).trans (le_max_right _ _)) _
  | memAlloc | while_done | while_step => exact hl.elim
  | _ => exact le_rfl

/-- Alloc-free code has non-positive net and zero peak growth. -/
theorem Exec.allocFree_space {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} (h : Exec S C c s τ s' t d p) (ha : c.AllocFree) : d ≤ 0 ∧ p ≤ 0 := by
  induction h with
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := ih₁ ha.1
    obtain ⟨h3, h4⟩ := ih₂ ha.2
    omega
  | memAlloc | memAllocI => exact ha.elim
  | ifNZ_true _ _ ih => obtain ⟨h1, h2⟩ := ih ha.1; omega
  | ifNZ_false _ _ ih => obtain ⟨h1, h2⟩ := ih ha.2; omega
  | while_done _ _ ihg => obtain ⟨h1, h2⟩ := ihg ha.1; omega
  | while_step _ _ _ _ ihg ihb ihl =>
    obtain ⟨h1, h2⟩ := ihg ha.1
    obtain ⟨h3, h4⟩ := ihb ha.2
    obtain ⟨h5, h6⟩ := ihl ha
    omega
  | _ => omega

/-! ## Framing -/

/-- Register frame rule: a register `c` does not write keeps its value, whatever the
oracle answers. -/
theorem Exec.frame_reg {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {r : Reg} (h : Exec S C c s τ s' t d p) (hr : ¬ c.Writes r) :
    s'.regs r = s.regs r := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Writes_seq, not_or] at hr
    rw [ih₂ hr.2, ih₁ hr.1]
  | query => exact regs_setRegs_of_not_mem _ _ hr
  | imm | mov | un | bin | memLen | memLoad => exact regs_setReg_ne _ _ hr
  | memAlloc | memAllocI | memFree | memStore | memPush | memPop => rfl
  | ifNZ_true _ _ ih => exact ih fun hh => hr (Or.inl hh)
  | ifNZ_false _ _ ih => exact ih fun hh => hr (Or.inr hh)
  | while_done _ _ ihg => exact ihg fun hh => hr (Or.inl hh)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hr, ihb fun hh => hr (Or.inr hh), ihg fun hh => hr (Or.inl hh)]

/-- Buffer frame rule: a buffer `c` does not touch keeps its contents. -/
theorem Exec.frame_buf {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {b : BufId} (h : Exec S C c s τ s' t d p) (hb : ¬ c.Touches b) :
    s'.bufs b = s.bufs b := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Touches_seq, not_or] at hb
    rw [ih₂ hb.2, ih₁ hb.1]
  | query => exact congrFun (bufs_setRegs _ _ _) b
  | imm | mov | un | bin | memLen | memLoad => rfl
  | memStore | memPush | memPop => exact bufs_setBuf_ne _ _ hb
  | memAlloc | memAllocI | memFree => exact bufs_allocBuf_ne _ _ hb
  | ifNZ_true _ _ ih => exact ih fun hh => hb (Or.inl hh)
  | ifNZ_false _ _ ih => exact ih fun hh => hb (Or.inr hh)
  | while_done _ _ ihg => exact ihg fun hh => hb (Or.inl hh)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hb, ihb fun hh => hb (Or.inr hh), ihg fun hh => hb (Or.inl hh)]

/-- Capacity frame rule: an untouched buffer keeps its reserved capacity. -/
theorem Exec.frame_cap {c : Stmt ι w} {s s' : State w} {τ : Transcript ι w} {t : ℕ}
    {d p : ℤ} {b : BufId} (h : Exec S C c s τ s' t d p) (hb : ¬ c.Touches b) :
    s'.caps b = s.caps b := by
  induction h with
  | skip => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [Touches_seq, not_or] at hb
    rw [ih₂ hb.2, ih₁ hb.1]
  | query => exact congrFun (caps_setRegs _ _ _) b
  | imm | mov | un | bin | memLen | memLoad => rfl
  | memStore | memPush | memPop => rfl
  | memAlloc | memAllocI | memFree => exact caps_allocBuf_ne _ _ hb
  | ifNZ_true _ _ ih => exact ih fun hh => hb (Or.inl hh)
  | ifNZ_false _ _ ih => exact ih fun hh => hb (Or.inr hh)
  | while_done _ _ ihg => exact ihg fun hh => hb (Or.inl hh)
  | while_step _ _ _ _ ihg ihb ihl =>
    rw [ihl hb, ihb fun hh => hb (Or.inr hh), ihg fun hh => hb (Or.inl hh)]

/-! ## The query rule, both ways -/

/-- Inversion of the query rule: a call terminates exactly on a well-shaped answer, and
then writes it into the destinations. -/
theorem Exec.query_iff {o : ι} {dsts args : List Reg} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} :
    Exec S C (.query o dsts args) s τ s' t d p ↔
      args.length = S.dom o ∧ dsts.length = S.cod o ∧ dsts.Nodup ∧
      ∃ ans, ans.length = S.cod o ∧ τ = [⟨o, args.map s.regs, ans⟩] ∧
        s' = s.setRegs dsts ans ∧ t = C.query o ∧ d = 0 ∧ p = 0 := by
  constructor
  · intro h
    cases h with
    | query ha hd hn hans => exact ⟨ha, hd, hn, _, hans, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨ha, hd, hn, ans, hans, rfl, rfl, rfl, rfl, rfl⟩
    exact .query ha hd hn hans

/-- An ill-shaped call site has no run at all: it faults. -/
theorem Exec.not_query_of_not_wellArity {o : ι} {dsts args : List Reg} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ}
    (hw : ¬ (Stmt.query (w := w) o dsts args).WellArity S) :
    ¬ Exec S C (.query o dsts args) s τ s' t d p := by
  intro h
  obtain ⟨ha, hd, hn, -⟩ := Exec.query_iff.mp h
  exact hw ⟨ha, hd, hn⟩

example : Exec tapeSpec (OCost.unit : OCost TapeOp) (Stmt.rand 3) (State.init 8)
    [⟨.rand, [], [7]⟩] ((State.init 8).setReg 3 7) 1 0 0 :=
  .query rfl rfl (by decide) rfl

end Caliper.Oracle
