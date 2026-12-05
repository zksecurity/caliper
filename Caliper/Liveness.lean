import Caliper.Examples

/-!
# Static register liveness

A purely syntactic, backward liveness analysis for `Stmt`: which registers hold a
value that some later instruction may still read, and how many are live *at once*.

The analysis computes, for a statement `c` and a set `after` of registers assumed
live after `c`:

* `Stmt.liveBefore c after`: an over-approximation of the registers live before `c`,
  read somewhere in or after `c` before being overwritten;
* `Stmt.regPeak c after`: an upper bound on the number of simultaneously live
  registers at any program point inside `c`.

`c.regPeak outs` is the register metric of the machine: peak register pressure of a
whole program whose results are the registers `outs`, live at exit. `Stmt.regPeak₀ c
:= c.regPeak ∅` is the case of a program that leaves nothing in registers (its
results, if any, are in buffers). Register lifetimes are static information, there
being no dynamic register indexing, so the register file's footprint is computed
from the code rather than metered at runtime; the dynamic `Exec` profile `(d, p)`
covers buffers only. `SpaceBound` below is the combined statement, working space =
buffer growth + `regPeak outs`, so no buffers-only number can be quoted as "the
memory". It is working space, not the absolute footprint: buffers already in memory
at entry, an input array for instance, are not counted.

Everything is computable (`Finset ℕ`), structural (no fixpoints; the `whileNZ` case
widens instead of iterating, see `Stmt.liveBefore`), and conservative: err on the
side of counting a register live.

An oracle call reads its argument registers and writes its answer registers, and is
otherwise a leaf like any other.

The main theorem `Stmt.regPeak_le_card_liveBefore_add_writesTotal` bounds the peak
by live-in registers plus register writes. For straight-line code the write count is
at most the unit-model static time plus `Stmt.extraAnswers`, the answer registers a
call fills beyond its first (`Stmt.Straight.writesTotal_le_staticTime_unit`): a call
is priced 1 however many words it answers, so those extra writes are not paid for in
time. This gives `Stmt.Straight.regPeak₀_le`, the liveness-side analogue of
`Exec.peak_le_time`. The two combine into `Exec.straight_space_le`: buffer
peak plus register peak is at most live-ins plus the unit-model running time (plus
`extraAnswers`), because the instructions covering the buffer words (per-word
allocation charges) and those covering the register slots (register-writing leaves)
are disjoint. For query-free code, and for code whose calls answer at most one word
(such as tape draws), `extraAnswers` is `0`.
-/

namespace Caliper

variable {ι : Type} {S : OSpec ι} {w : ℕ}

/-! ## Per-instruction register footprints -/

/-- The registers an instruction *reads*. On compound statements this unions the
whole subtree, which is what the `whileNZ` widening needs (`Stmt.usesSet`); the
backward dataflow only consults it at leaves. -/
def Stmt.readsSet : Stmt ι w → Finset ℕ
  | .skip => ∅
  | .seq c₁ c₂ => c₁.readsSet ∪ c₂.readsSet
  | .query _ _ args => args.toFinset
  | .imm _ _ => ∅
  | .mov _ a => {a}
  | .un _ _ a => {a}
  | .bin _ _ a b => {a, b}
  | .memResize _ n => {n}
  | .memResizeI _ _ => ∅
  | .memLen _ _ => ∅
  | .memLoad _ _ i => {i}
  | .memStore _ i src => {i, src}
  | .ifNZ c t e => insert c (t.readsSet ∪ e.readsSet)
  | .whileNZ g c b => insert c (g.readsSet ∪ b.readsSet)

/-- The registers an instruction *writes*, i.e. the `Stmt.Writes` relation as a
computable set. Like `Stmt.readsSet`, compound statements union the subtree, but the
dataflow only consults leaves. -/
def Stmt.writesSet : Stmt ι w → Finset ℕ
  | .skip => ∅
  | .seq c₁ c₂ => c₁.writesSet ∪ c₂.writesSet
  | .query _ dsts _ => dsts.toFinset
  | .imm d _ => {d}
  | .mov d _ => {d}
  | .un _ d _ => {d}
  | .bin _ d _ _ => {d}
  | .memResize _ _ => ∅
  | .memResizeI _ _ => ∅
  | .memLen d _ => {d}
  | .memLoad d _ _ => {d}
  | .memStore _ _ _ => ∅
  | .ifNZ _ t e => t.writesSet ∪ e.writesSet
  | .whileNZ g _ b => g.writesSet ∪ b.writesSet

/-- All registers read anywhere in the subtree, the *use* set the `whileNZ` widening
needs. Definitionally `Stmt.readsSet`, which already unions over sub-statements; the
separate name marks where a whole-subtree union is meant. -/
def Stmt.usesSet : Stmt ι w → Finset ℕ := Stmt.readsSet

/-! ## The backward analysis -/

/-- Live registers *before* `c`, given the set `after` live after it.

* Leaves: `(after \ writesSet) ∪ readsSet`; the write kills, the reads gen.
* `seq` composes right to left; `ifNZ` joins the branches and adds the condition
  register.
* `whileNZ g c b` widens instead of iterating a fixpoint. With
  `U := insert c (g.usesSet ∪ b.usesSet)`, everything the loop reads anywhere plus
  the verdict register, the result is `g.liveBefore (after ∪ U) ∪ after`.

  Invariant: every register any iteration may read, in the guard or the body,
  before writing it is in the result, and so is everything in `after`. A register
  live at the guard/body branch point is either read later inside some iteration
  before being written, hence in `U`, or live after the loop, hence in `after`, so
  `after ∪ U` over-approximates every live-after set the guard can face, including
  the fixpoint a Kildall iteration would converge to. The extra `∪ after` is
  inclusion-side conservatism: a guard could kill a member of `after` the exit path
  never reads, and it stays live anyway. The analysis stays one structural
  recursion. -/
def Stmt.liveBefore : Stmt ι w → Finset ℕ → Finset ℕ
  | .seq c₁ c₂, after => c₁.liveBefore (c₂.liveBefore after)
  | .ifNZ c t e, after => insert c (t.liveBefore after ∪ e.liveBefore after)
  | .whileNZ g c b, after =>
      g.liveBefore (after ∪ insert c (g.usesSet ∪ b.usesSet)) ∪ after
  | c, after => (after \ c.writesSet) ∪ c.readsSet

/-- Peak number of simultaneously live registers at any program point in `c`,
threading the same after-sets as `Stmt.liveBefore`. At a leaf the two candidate
points are before the instruction (`|liveBefore|`) and at the write
(`|after ∪ writesSet|`, the destination materialized while everything live-after
persists). `whileNZ` prices guard and body against the widened after-set `after ∪ U`
its `liveBefore` uses. -/
def Stmt.regPeak : Stmt ι w → Finset ℕ → ℕ
  | .seq c₁ c₂, after => max (c₁.regPeak (c₂.liveBefore after)) (c₂.regPeak after)
  | .ifNZ c t e, after =>
      max (insert c (t.liveBefore after ∪ e.liveBefore after)).card
        (max (t.regPeak after) (e.regPeak after))
  | .whileNZ g c b, after =>
      max (g.liveBefore (after ∪ insert c (g.usesSet ∪ b.usesSet)) ∪ after).card
        (max (g.regPeak (after ∪ insert c (g.usesSet ∪ b.usesSet)))
          (b.regPeak (after ∪ insert c (g.usesSet ∪ b.usesSet))))
  | c, after => max ((after \ c.writesSet) ∪ c.readsSet).card (after ∪ c.writesSet).card

/-- Peak register pressure of a whole program that leaves nothing live in registers
at exit. A program whose postcondition reads registers needs `c.regPeak outs`, with
`outs` the registers it reads (`SpaceBound`): `regPeak₀` can be smaller. -/
def Stmt.regPeak₀ (c : Stmt ι w) : ℕ := c.regPeak ∅

/-! ## Unfolding lemmas (definitional, for calculation) -/

@[simp] theorem Stmt.liveBefore_seq (c₁ c₂ : Stmt ι w) (after : Finset ℕ) :
    (c₁ ;; c₂).liveBefore after = c₁.liveBefore (c₂.liveBefore after) := rfl

@[simp] theorem Stmt.liveBefore_ifNZ (c : Reg) (t e : Stmt ι w) (after : Finset ℕ) :
    (Stmt.ifNZ c t e).liveBefore after
      = insert c (t.liveBefore after ∪ e.liveBefore after) := rfl

@[simp] theorem Stmt.regPeak_seq (c₁ c₂ : Stmt ι w) (after : Finset ℕ) :
    (c₁ ;; c₂).regPeak after
      = max (c₁.regPeak (c₂.liveBefore after)) (c₂.regPeak after) := rfl

@[simp] theorem Stmt.regPeak_ifNZ (c : Reg) (t e : Stmt ι w) (after : Finset ℕ) :
    (Stmt.ifNZ c t e).regPeak after
      = max ((Stmt.ifNZ c t e).liveBefore after).card
          (max (t.regPeak after) (e.regPeak after)) := rfl

/-! ## Basic lemmas -/

/-- Whatever is live after `c` and not written by `c` is live before `c`:
`liveBefore` never drops a survivor. -/
theorem Stmt.sdiff_writesSet_subset_liveBefore (c : Stmt ι w) (after : Finset ℕ) :
    after \ c.writesSet ⊆ c.liveBefore after := by
  induction c generalizing after with
  | seq c₁ c₂ ih₁ ih₂ =>
    intro x hx
    simp only [Stmt.writesSet, Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    exact ih₁ _ <| Finset.mem_sdiff.mpr
      ⟨ih₂ _ (Finset.mem_sdiff.mpr ⟨hx.1, hx.2.2⟩), hx.2.1⟩
  | ifNZ c t e iht ihe =>
    intro x hx
    simp only [Stmt.writesSet, Finset.mem_sdiff, Finset.mem_union, not_or] at hx
    exact Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      iht _ (Finset.mem_sdiff.mpr ⟨hx.1, hx.2.1⟩)
  | whileNZ g c b ihg ihb =>
    exact fun x hx => Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1
  | _ => exact fun x hx => Finset.mem_union_left _ hx

/-- `liveBefore` only ever adds registers the statement reads: it is contained
in `after ∪ readsSet`. -/
theorem Stmt.liveBefore_subset (c : Stmt ι w) (after : Finset ℕ) :
    c.liveBefore after ⊆ after ∪ c.readsSet := by
  induction c generalizing after with
  | seq c₁ c₂ ih₁ ih₂ =>
    intro x hx
    simp only [Stmt.readsSet, Finset.mem_union]
    rcases Finset.mem_union.mp (ih₁ _ hx) with hx₁ | hx₁
    · rcases Finset.mem_union.mp (ih₂ _ hx₁) with hx₂ | hx₂
      · exact Or.inl hx₂
      · exact Or.inr (Or.inr hx₂)
    · exact Or.inr (Or.inl hx₁)
  | ifNZ c t e iht ihe =>
    intro x hx
    simp only [Stmt.readsSet, Finset.mem_union, Finset.mem_insert]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp (iht _ hx) with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr (Or.inl hx))
      · rcases Finset.mem_union.mp (ihe _ hx) with hx | hx
        · exact Or.inl hx
        · exact Or.inr (Or.inr (Or.inr hx))
  | whileNZ g c b ihg ihb =>
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp (ihg _ hx) with hx | hx
      · exact hx
      · exact Finset.mem_union_right _
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    · exact Finset.mem_union_left _ hx
  | _ =>
    exact fun x hx => Finset.union_subset_union Finset.sdiff_subset
      (Finset.Subset.refl _) hx

/-- Monotonicity of `liveBefore` in the after-set: enlarging what is assumed live
after a statement can only enlarge what is live before it. -/
theorem Stmt.liveBefore_mono (c : Stmt ι w) :
    ∀ {a a' : Finset ℕ}, a ⊆ a' → c.liveBefore a ⊆ c.liveBefore a' := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ => exact fun h => ih₁ (ih₂ h)
  | ifNZ c t e iht ihe =>
    exact fun h =>
      Finset.insert_subset_insert _ (Finset.union_subset_union (iht h) (ihe h))
  | whileNZ g c b ihg ihb =>
    exact fun h => Finset.union_subset_union
      (ihg (Finset.union_subset_union h (Finset.Subset.refl _))) h
  | _ =>
    exact fun h => Finset.union_subset_union
      (Finset.sdiff_subset_sdiff h (Finset.Subset.refl _)) (Finset.Subset.refl _)

/-- Monotonicity of `regPeak` in the after-set: pricing a statement against a larger
live-after set can only raise the peak. -/
theorem Stmt.regPeak_mono (c : Stmt ι w) :
    ∀ {a a' : Finset ℕ}, a ⊆ a' → c.regPeak a ≤ c.regPeak a' := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
    exact fun h => max_le_max (ih₁ (c₂.liveBefore_mono h)) (ih₂ h)
  | ifNZ c t e iht ihe =>
    exact fun h =>
      max_le_max (Finset.card_le_card ((Stmt.ifNZ c t e).liveBefore_mono h))
        (max_le_max (iht h) (ihe h))
  | whileNZ g c b ihg ihb =>
    intro a a' h
    have hA := Finset.union_subset_union h
      (Finset.Subset.refl (insert c (g.usesSet ∪ b.usesSet)))
    exact max_le_max (Finset.card_le_card ((Stmt.whileNZ g c b).liveBefore_mono h))
      (max_le_max (ihg hA) (ihb hA))
  | _ =>
    exact fun h =>
      max_le_max
        (Finset.card_le_card (Finset.union_subset_union
          (Finset.sdiff_subset_sdiff h (Finset.Subset.refl _)) (Finset.Subset.refl _)))
        (Finset.card_le_card (Finset.union_subset_union h (Finset.Subset.refl _)))

/-! ## The main bound: peak ≤ live-ins + register-writing instructions -/

/-- The number of *register writes* at leaves: one per `imm`/`mov`/`un`/`bin`/`memLen`/
`memLoad`, and one per answer register of a call, counted through all branches and
loop bodies. Not an instruction count: memory-only instructions write no register
and are not counted, which is what lets the straight-line corollary count only register-writing
instructions; the free `memResizeI _ 0` writes none. -/
def Stmt.writesTotal : Stmt ι w → ℕ
  | .seq c₁ c₂ => c₁.writesTotal + c₂.writesTotal
  | .query _ dsts _ => dsts.length
  | .imm .. => 1
  | .mov .. => 1
  | .un .. => 1
  | .bin .. => 1
  | .memLen .. => 1
  | .memLoad .. => 1
  | .ifNZ _ t e => t.writesTotal + e.writesTotal
  | .whileNZ g _ b => g.writesTotal + b.writesTotal
  | _ => 0

/-- A statement writes at most `writesTotal` distinct registers. -/
theorem Stmt.card_writesSet_le_writesTotal (c : Stmt ι w) :
    c.writesSet.card ≤ c.writesTotal := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)
  | ifNZ c t e iht ihe =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add iht ihe)
  | whileNZ g c b ihg ihb =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihg ihb)
  | query => exact List.toFinset_card_le _
  | _ => simp [Stmt.writesSet, Stmt.writesTotal]

/-- Running a statement backward loses at most `writesTotal` registers from the live
set: `|after| ≤ |liveBefore| + writesTotal`. Read forward, every register live at
exit was live at entry or was written along the way. -/
theorem Stmt.card_le_card_liveBefore_add_writesTotal (c : Stmt ι w) (after : Finset ℕ) :
    after.card ≤ (c.liveBefore after).card + c.writesTotal := by
  have h1 : after.card ≤ (after \ c.writesSet).card + c.writesSet.card :=
    Finset.card_le_card_sdiff_add_card
  have h2 := Finset.card_le_card (c.sdiff_writesSet_subset_liveBefore after)
  have h3 := c.card_writesSet_le_writesTotal
  omega

/-- The leaf shape of the headline bound: at a write point the live set is the
survivors-plus-reads set with the destination re-added, so its card exceeds the
live-before card by at most the (≤ 1) written registers. -/
private theorem leaf_peak_bound {after W R : Finset ℕ} {k : ℕ} (hW : W.card ≤ k) :
    max ((after \ W) ∪ R).card (after ∪ W).card ≤ ((after \ W) ∪ R).card + k := by
  have h1 : after ∪ W ⊆ ((after \ W) ∪ R) ∪ W := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · by_cases hxW : x ∈ W
      · exact Finset.mem_union_right _ hxW
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxW⟩))
    · exact Finset.mem_union_right _ hx
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

/-- The peak live-register count is at most the live-in count plus the number of
register-writing instructions:

    regPeak c after ≤ |liveBefore c after| + writesTotal c

At every program point the live set is contained in the registers live on entry
union those written by the instructions executed so far; a live register's value had
to come from somewhere. Live-in registers, read before ever being written, count
toward the peak and are not written by the program, which is why the `|liveBefore|`
summand cannot be dropped. -/
theorem Stmt.regPeak_le_card_liveBefore_add_writesTotal (c : Stmt ι w)
    (after : Finset ℕ) :
    c.regPeak after ≤ (c.liveBefore after).card + c.writesTotal := by
  induction c generalizing after with
  | seq c₁ c₂ ih₁ ih₂ =>
    have h₁ := ih₁ (c₂.liveBefore after)
    have h₂ := ih₂ after
    have hmid := c₁.card_le_card_liveBefore_add_writesTotal (c₂.liveBefore after)
    simp only [Stmt.regPeak_seq, Stmt.liveBefore_seq, Stmt.writesTotal]
    omega
  | ifNZ c t e iht ihe =>
    have ht := iht after
    have he := ihe after
    have hlt : (t.liveBefore after).card
        ≤ (insert c (t.liveBefore after ∪ e.liveBefore after)).card :=
      Finset.card_le_card (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    have hle : (e.liveBefore after).card
        ≤ (insert c (t.liveBefore after ∪ e.liveBefore after)).card :=
      Finset.card_le_card (Finset.subset_union_right.trans (Finset.subset_insert _ _))
    simp only [Stmt.regPeak_ifNZ, Stmt.liveBefore_ifNZ, Stmt.writesTotal]
    omega
  | whileNZ g c b ihg ihb =>
    -- the widened after-set the loop prices everything against
    have hg := ihg (after ∪ insert c (g.usesSet ∪ b.usesSet))
    have hb := ihb (after ∪ insert c (g.usesSet ∪ b.usesSet))
    -- the body's live-before stays inside the widened set: its reads are in `U`
    have hbsub : (b.liveBefore (after ∪ insert c (g.usesSet ∪ b.usesSet))).card
        ≤ (after ∪ insert c (g.usesSet ∪ b.usesSet)).card := by
      refine Finset.card_le_card ((b.liveBefore_subset _).trans
        (Finset.union_subset (Finset.Subset.refl _) fun x hx => ?_))
      exact Finset.mem_union_right _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
    -- the widened set is recovered from the guard's live-before plus its writes
    have hA := g.card_le_card_liveBefore_add_writesTotal
      (after ∪ insert c (g.usesSet ∪ b.usesSet))
    have hlg : (g.liveBefore (after ∪ insert c (g.usesSet ∪ b.usesSet))).card
        ≤ (g.liveBefore (after ∪ insert c (g.usesSet ∪ b.usesSet)) ∪ after).card :=
      Finset.card_le_card Finset.subset_union_left
    simp only [Stmt.regPeak, Stmt.liveBefore, Stmt.writesTotal]
    omega
  | _ => exact leaf_peak_bound (Stmt.card_writesSet_le_writesTotal _)

/-! ## The straight-line corollary: peak ≤ live-ins + running time -/

/-- Answer registers beyond the first, summed over every call in the subtree: the
register writes a call gets without paying time for them, a call being priced 1
however many words it answers. -/
def Stmt.extraAnswers : Stmt ι w → ℕ
  | .seq c₁ c₂ => c₁.extraAnswers + c₂.extraAnswers
  | .query _ dsts _ => dsts.length - 1
  | .ifNZ _ t e => t.extraAnswers + e.extraAnswers
  | .whileNZ g _ b => g.extraAnswers + b.extraAnswers
  | _ => 0

/-- Code whose calls all answer at most one word, query-free code in particular, has
no extra answers. -/
theorem Stmt.extraAnswers_eq_zero_of_queryFree {c : Stmt ι w} (h : c.QueryFree) :
    c.extraAnswers = 0 := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ | ifNZ _ c₁ c₂ ih₁ ih₂ | whileNZ c₁ _ c₂ ih₁ ih₂ =>
    simp [Stmt.extraAnswers, ih₁ h.1, ih₂ h.2]
  | query => exact h.elim
  | _ => rfl

/-- For straight-line code the register-write count is bounded by the unit-model
static time plus the extra answers: every register-writing leaf (`imm`/`mov`/`un`/
`bin`/`memLen`/`memLoad`) costs exactly 1 in `CostModel.unit`, a call costs 1 and
writes `1 + (its extra answers)` registers at most, and every other leaf costs ≥ 0
and writes no register, so is not counted (the free `memResizeI _ 0` among them). `Straight` excludes `ifNZ`/`whileNZ`/dynamic `memResize`, so no `max`/loop
shapes arise. -/
theorem Stmt.Straight.writesTotal_le_staticTime_unit {c : Stmt ι w} (h : c.Straight) :
    c.writesTotal ≤ c.staticTime CostModel.unit + c.extraAnswers := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
    have := ih₁ h.1
    have := ih₂ h.2
    simp only [Stmt.writesTotal, Stmt.staticTime, Stmt.extraAnswers]
    omega
  | memResize | ifNZ | whileNZ => exact h.elim
  | query => simp only [Stmt.writesTotal, Stmt.staticTime, Stmt.extraAnswers]; omega
  | _ => simp [Stmt.writesTotal, Stmt.staticTime, Stmt.extraAnswers, CostModel.unit]

/-- Straight-line code: peak register pressure ≤ live-ins + running time (+ extra
answers). With nothing live at exit, the peak live-register count is bounded by the
live-in count (registers read before ever being written, the program's inputs, which
cost no time to produce) plus the exact unit-model running time, plus the answer
registers calls fill beyond their first. The liveness-side analogue of
`Exec.peak_le_time`, read off the syntax alone. -/
theorem Stmt.Straight.regPeak₀_le {c : Stmt ι w} (h : c.Straight) :
    c.regPeak₀ ≤ (c.liveBefore ∅).card + c.staticTime CostModel.unit + c.extraAnswers :=
  (c.regPeak_le_card_liveBefore_add_writesTotal ∅).trans
    (by have := h.writesTotal_le_staticTime_unit; omega)

/-! ## The combined footprint: buffers + registers

Working space is two summands: the dynamic buffer profile (the `(d, p)` indices of
`Exec`/`SpaceTriple`, metering growth of the buffer lengths over the start state)
plus the static register peak `Stmt.regPeak`, read off the code. Registers are
memory, counted statically because register liveness is static information, not
because they are free. `SpaceBound` packages the sum as the number a space claim
should quote, so a buffers-only figure cannot masquerade as "the memory".

The register peak is taken with the program's result registers `outs` live at exit,
and `SpaceBound` requires the postcondition to read no other register
(`ReadsOnlyRegs`): a frame sized by the peak then keeps every register the
postcondition reads. `regPeak₀` alone would undercount a program returning values in
registers, as a value nothing reads after the last instruction is dead there.

The buffer summand is growth, so the sum is working space, not the absolute
footprint: the buffers already allocated at entry are not counted. An absolute bound
adds `s.liveMem B` for the start state `s` (`Exec.reaches_liveMem_le_peak`). -/

/-- `ReadsOnlyRegs Q outs`: the registers `Q` reads are among `outs`; replacing every
other register by any value keeps `Q`. -/
def ReadsOnlyRegs (Q : State w → Prop) (outs : Finset ℕ) : Prop :=
  ∀ s (r : Reg → Word w), (∀ i ∈ outs, r i = s.regs i) → Q s → Q { s with regs := r }

/-- A postcondition that reads no register reads only the registers in any set. -/
theorem ReadsOnlyRegs.of_bufs {Q : State w → Prop} {outs : Finset ℕ}
    (h : ∀ s (r : Reg → Word w), Q s → Q { s with regs := r }) : ReadsOnlyRegs Q outs :=
  fun s r _ hq => h s r hq

/-- `SpaceBound S C P c Q outs M`: from any state satisfying `P`, `c` terminates in a
state satisfying `Q`, with working space at most `M`: the peak buffer growth over the
start state plus the inferred register peak `c.regPeak outs`, where `outs` holds
every register `Q` reads. The buffer side is an ordinary `SpaceTriple`, the register
side a compile-time constant of the code. Buffers present at entry are not counted. -/
def SpaceBound (S : OSpec ι) (C : CostModel) (P : State w → Prop) (c : Stmt ι w)
    (Q : State w → Prop) (outs : Finset ℕ) (M : ℤ) : Prop :=
  ReadsOnlyRegs Q outs ∧
    ∃ D Mbuf : ℤ, SpaceTriple S C P c Q D Mbuf ∧ Mbuf + (c.regPeak outs : ℤ) ≤ M

/-- Intro rule for `SpaceBound`: a buffer-side `SpaceTriple` plus the register
peak with the postcondition's registers live at exit, summed. -/
theorem SpaceTriple.spaceBound {C : CostModel} {P Q : State w → Prop}
    {c : Stmt ι w} {outs : Finset ℕ} {D Mbuf M : ℤ} (hQ : ReadsOnlyRegs Q outs)
    (h : SpaceTriple S C P c Q D Mbuf) (hM : Mbuf + (c.regPeak outs : ℤ) ≤ M) :
    SpaceBound S C P c Q outs M :=
  ⟨hQ, D, Mbuf, h, hM⟩

/-! ### Time ≥ working space, on the straight fragment

The buffer peak is covered by the per-word resize charges and the register peak,
beyond live-ins, by the register-writing leaves. Those two instruction sets are
disjoint, a resize writing no register, so the two space summands fit inside a
*single* running time rather than two copies of it. -/

/-- Total buffer words a statement can acquire, summed over every
`memResizeI` immediate (the dynamic `memResize` is excluded from `Stmt.Straight`,
where this bound is used). On straight code it bounds the peak of every
execution (`Exec.straight_peak_le_allocTotal`). -/
def Stmt.allocTotal : Stmt ι w → ℕ
  | .seq c₁ c₂ => c₁.allocTotal + c₂.allocTotal
  | .memResizeI _ n => n.toNat
  | .ifNZ _ t e => t.allocTotal + e.allocTotal
  | .whileNZ g _ b => g.allocTotal + b.allocTotal
  | _ => 0

/-- On straight-line code the buffer peak never exceeds the total immediate
resize length: a syntactic bound, in any cost model. -/
theorem Exec.straight_peak_le_allocTotal {C : CostModel} {c : Stmt ι w}
    {s s' : State w} {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (h : Exec S C c s τ s' t d p)
    (hs : c.Straight) : p ≤ (c.allocTotal : ℤ) := by
  induction h with
  | seq h₁ h₂ ih₁ ih₂ =>
    have hn := h₁.net_le_peak
    have h₁' := ih₁ hs.1
    have h₂' := ih₂ hs.2
    simp only [Stmt.allocTotal]
    push_cast
    omega
  | memResize | ifNZ_true | ifNZ_false | while_done | while_step => exact hs.elim
  | memResizeI => simp only [Stmt.allocTotal]; omega
  | _ => omega

/-- Straight-line accounting is disjoint: the allocation words and the
register-writing leaves are covered by *different* instructions, so their
charges add up inside the unit-model static time (plus the extra answers). -/
theorem Stmt.Straight.allocTotal_add_writesTotal_le_staticTime_unit {c : Stmt ι w}
    (h : c.Straight) :
    c.allocTotal + c.writesTotal ≤ c.staticTime CostModel.unit + c.extraAnswers := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
    have := ih₁ h.1
    have := ih₂ h.2
    simp only [Stmt.allocTotal, Stmt.writesTotal, Stmt.staticTime, Stmt.extraAnswers]
    omega
  | memResize | ifNZ | whileNZ => exact h.elim
  | query =>
    simp only [Stmt.allocTotal, Stmt.writesTotal, Stmt.staticTime, Stmt.extraAnswers]
    omega
  | _ =>
    simp [Stmt.allocTotal, Stmt.writesTotal, Stmt.staticTime, Stmt.extraAnswers,
      CostModel.unit]

/-- Straight-line code: working space ≤ live-ins + running time (+ extra answers).
Buffer peak `p` plus the inferred register peak `regPeak outs`, with the registers
`outs` live at exit, is bounded by the live-in count plus the *single* unit-model
running time `t`, plus the answer registers calls fill beyond their first. The buffer words are covered by the per-word
allocation charges (`Exec.straight_peak_le_allocTotal`), the registers beyond the
live-ins by their first-write instructions
(`Stmt.regPeak_le_card_liveBefore_add_writesTotal`), and the two instruction sets
are disjoint (`Stmt.Straight.allocTotal_add_writesTotal_le_staticTime_unit`), so the
sum fits in `t`, not `2t`. -/
theorem Exec.straight_space_le {c : Stmt ι w} {s s' : State w}
    {τ : Transcript ι w} {t : ℕ} {d p : ℤ} (hexec : Exec S CostModel.unit c s τ s' t d p)
    (h : c.Straight) (outs : Finset ℕ) :
    p + (c.regPeak outs : ℤ) ≤ ((c.liveBefore outs).card + t + c.extraAnswers : ℤ) := by
  have h1 := hexec.straight_peak_le_allocTotal h
  have h2 := c.regPeak_le_card_liveBefore_add_writesTotal outs
  have h3 := h.allocTotal_add_writesTotal_le_staticTime_unit
  have h4 := hexec.straight_time_eq h
  omega

/-! ## Demos

Inferred register peaks for the example programs, and their combined (`SpaceBound`)
statements. These numbers are the register footprint, quoted alongside the
buffers-only interpreter pins of `Examples.lean`. -/

/- `SumBuf.code 0`, also exactly the builder's output for `sumB`: inferred peak 6.
The loop widening keeps all six registers live across the guard/branch point (`r3`'s
verdict is materialized while `r0-r2, r4, r5` stay in `U`), matching the 6 registers
the program names. -/

/-- info: 6 -/
#guard_msgs in
#eval (Examples.SumBuf.code (ι := Empty) (w := 64) 0).regPeak₀

/- The inferred live-*in* set of `SumBuf.code` is `{4, 5}`, an artifact of the loop
widening: `r4`/`r5` are read somewhere in the body, so the analysis assumes an
iteration might read them before the body's own writes. Every iteration in fact
writes them first, and a fixpoint analysis would infer `∅`. -/

/-- info: [4, 5] -/
#guard_msgs in
#eval ((Examples.SumBuf.code (ι := Empty) (w := 64) 0).liveBefore ∅).sort (· ≤ ·)

/- `ScopedSumSq.code` (`3² + 4²`, five registers named): inferred peak 2, since each
stage's scratch is dead the moment its `mul` consumes it, so at most two *values*
need slots at once. Brackets around name lifetimes would say 3, counting stage-1
result, stage-2 scratch and stage-2 result as coexisting names. -/

/-- info: 2 -/
#guard_msgs in
#eval (Examples.ScopedSumSq.code (ι := Empty)).regPeak₀

/-- A temp dying early, hand-written: 4 registers are *named* (`r0`-`r3`), but
`r0`/`r1` die at the first `add` and `r2` is consumed by the last instruction,
so at most 2 are ever live at once: peak below registers mentioned. -/
def tempDies : Stmt ι 64 :=
  .imm 0 1 ;; .imm 1 2 ;; .bin .add 2 0 1 ;; .bin .add 2 2 2 ;; .un .isZero 3 2

/-- info: 2 -/
#guard_msgs in
#eval (tempDies (ι := Empty)).regPeak₀

/-- An oracle call reads its arguments and writes its answers: `r2, r3 ← H(r0, r1)`
then `r4 ← r2 + r3`. The live-ins are the call's arguments, the peak is 2, and the
second answer register is the one write the call gets without paying time for it. -/
def hashThenAdd : Stmt Unit 64 := .query () [2, 3] [0, 1] ;; .bin .add 4 2 3

/-- info: ([0, 1], 2, 1) -/
#guard_msgs in
#eval ((hashThenAdd.liveBefore ∅).sort (· ≤ ·), hashThenAdd.regPeak₀,
  hashThenAdd.extraAnswers)

/-! ### Combined (`SpaceBound`) statements for the examples

Each pairs the buffer-side `SpaceTriple` proved in `Examples.lean` with the inferred
register peak, the registers the postcondition reads live at exit: the working space
a space claim should quote. Buffers the program is given at entry are not counted. -/

/-- `ScopedSumSq`, result in `r4`: buffer growth 0 + register peak 2 = working space 2. -/
theorem ScopedSumSq.space_bound {C : CostModel} :
    SpaceBound S C (fun _ => True) Examples.ScopedSumSq.code (fun _ => True) {4} 2 :=
  Examples.ScopedSumSq.space_spec.spaceBound (.of_bufs fun _ _ h => h)
    (by have : (Examples.ScopedSumSq.code (ι := ι)).regPeak {4} = 2 := rfl
        omega)

/-- `SumBuf` (on buffer 0), result in `r0`: buffer growth 0 + register peak 6 =
working space 6, alongside its linear time bound. The input array, `arr.size` words
already in buffer 0 at entry, is not counted. -/
theorem SumBuf.space_bound {C : CostModel} (arr : Array (Word 64))
    (hsz : arr.size < 2 ^ 64) :
    SpaceBound S C (fun s => s.bufs 0 = arr) (Examples.SumBuf.code 0)
      (fun s => s.regs 0 = Examples.SumBuf.sumTo arr arr.size) {0} 6 :=
  (Examples.SumBuf.spec 0 arr hsz).space.spaceBound
    (fun s r hr h => by simpa [hr 0 (by simp)] using h)
    (by have : (Examples.SumBuf.code (ι := ι) (w := 64) 0).regPeak {0} = 6 := rfl
        omega)

/-- `ScratchLoop` (on buffer 0), result in a buffer: buffer growth 1 + register peak
5 = working space 6, independent of the trip count: memory reuse in the buffer
summand, static inference in the register summand. -/
theorem ScratchLoop.space_bound {C : CostModel} (n : ℕ) (hn : n < 2 ^ 64) :
    SpaceBound S C (fun s => s.regs 2 = BitVec.ofNat 64 n)
      (Examples.ScratchLoop.code 0)
      (fun s => s.bufs 0 = #[]) ∅ 6 :=
  (Examples.ScratchLoop.spec 0 n hn (by decide)).space.spaceBound (.of_bufs fun _ _ h => h)
    (by have : (Examples.ScratchLoop.code (ι := ι) (w := 64) 0).regPeak ∅ = 5 := by
          simp only [Examples.ScratchLoop.code, Stmt.regPeak, Stmt.liveBefore,
            Stmt.readsSet, Stmt.writesSet, Stmt.usesSet]
          decide
        omega)

/-- `Iota` (on buffer 0), result in a buffer: buffer growth `n` + register peak 4 =
working space `n + 4`, the one genuinely linear-space example. -/
theorem Iota.space_bound {C : CostModel} (n : ℕ) (hn : n < 2 ^ 64) :
    SpaceBound S C (fun s => s.regs 2 = BitVec.ofNat 64 n)
      (Examples.Iota.code 0)
      (fun s => s.bufs 0 = Examples.Iota.iotaTo 64 n) ∅ ((n : ℤ) + 4) :=
  (Examples.Iota.spec 0 n hn).space.spaceBound (.of_bufs fun _ _ h => h)
    (by have : (Examples.Iota.code (ι := ι) (w := 64) 0).regPeak ∅ = 4 := rfl
        omega)

/-- A program returning values in registers needs them in its frame: eight
immediates into `r0..r7` have nothing live at exit, so peak 1, but with all eight
results live the peak is 8. `SpaceBound` uses the latter, as its postcondition must
read only the registers counted live at exit. -/
def eightImms : Stmt ι 64 :=
  .imm 0 0 ;; .imm 1 1 ;; .imm 2 2 ;; .imm 3 3 ;; .imm 4 4 ;; .imm 5 5 ;; .imm 6 6 ;;
    .imm 7 7

/-- info: (1, 8) -/
#guard_msgs in
#eval ((eightImms (ι := Empty)).regPeak₀, (eightImms (ι := Empty)).regPeak (.range 8))

/- `nestedB` (`3² + 3²`, 3 names): inferred peak 1 with its result live at exit,
each value dying at the instruction producing its successor. With its buffers-only
profile (0, 0), working space 1. -/

/-- info: 1 -/
#guard_msgs in
#eval let (r, c) := Build.build (Examples.nestedB (ι := Empty)); c.regPeak {r}

/- `pairProg` (the array-of-pairs demo, 34 register names): inferred peak 3 with its
result live at exit. With its buffer peak 4 (`pairDemo` pin in `Examples.lean`),
working space 7, against the 38 a name count would give. -/

/-- info: 3 -/
#guard_msgs in
#eval let (r, c) := Examples.pairProg (ι := Empty); c.regPeak {r}

end Caliper
