import CaliperOracle.Tape
import CaliperOracle.Lift
import CaliperOracle.RO
import CaliperOracle.Loop
import CaliperOracle.Interp
import Caliper.Examples

/-!
# Worked example: reusing specifications across oracle worlds (R5 end to end)

The example of the design of record (`docs/design/oracles.md` §10, step 10 of §14). Three
pieces, each proved once in its own world, are put together in a game over two oracles,
the tape and a lazily sampled random oracle, with no proof repeated:

1. **A tape-only subroutine** `sample2` (two draws and an `xor`), proved once against the
   stateless uniform sampler `uniformImpl` for *every* price table (`sample2_spec`).
2. **A legacy deterministic routine** from the main library, `Caliper.Examples.swapCode`
   (swap `r0` and `r1` through `r2`). Its existing `Caliper.Triple` (`swapCode_spec`) is
   framed on `r3` with the old library's `Caliper.Triple.frame_reg` (`mix_spec`) and enters
   the oracle world through `Triple.of_legacy` and `ProbTriple.of_triple`.
3. **The random oracle's consistency spec** `lazyRO_hash_extends`. After a hash call the
   table maps the input to the answer, and earlier entries stay fixed.

`game` runs `sample2.mapO .inl`, then the legacy swap, then `hash` on `r3` into `r4`, over
`TapeOp ⊕ ROIdx`. `game_spec` is proved with `ProbTriple.lift` along `Embed.inl` (tape)
and `Embed.inr` (RO), `of_triple` (legacy), and `seq`. Its postcondition mentions the RO
table: `st.2 [s.regs 3] = some (s.regs 4)`, and the table extends the initial one. The
price is read off the game's table definitionally: `C.query (.inl .rand)`,
`C.query (.inr .hash)`, `C.bin .xor`, `C.mov`.

Also here:
* `game_param`: the same game for **any** implementation of the RO interface that meets a
  one-call hash contract, instantiated to the lazy RO (`game_spec_of_param`) and to a
  real hash function (`game_spec_realHash`).
* `game_spec_three` and `sample2_spec_three`: reuse in a three-oracle world
  `(Tape ⊕ RO) ⊕ Adv`, the second through `Embed.trans`, with the adversary's state framed.
* An executable replay of `game` with the seeded RO `lazyROD` and a fixed tape (`decide`).

Two small generic rules are proved here because the example needs them:
* `frame_unwritten`, a register frame for `ProbTriple`;
* `ghost`, ghost-variable elimination.

**Deviation from §10.** `sample2` draws into `r0`, `r1` (not `r1`, `r2`), so that the
legacy swap, which uses `r2` as scratch, keeps the functional fact `r3 = r0 ^^^ r1`. With
the design's registers that fact would be destroyed and the post would say nothing about
the registers.
-/

open scoped ENNReal

namespace Caliper.Oracle.ROReuse

open Caliper (Reg Word BinOp CostModel)
open Caliper.Oracle

variable {w : ℕ}

/-! ## One uniform distribution -/

/-- The RO's sampling distribution and the tape instance's are the same constant (RO.lean
defines it separately only to stay independent of the tape module). -/
theorem roUniform_eq_uniformPMF : roUniform w = uniformPMF w := rfl

/-! ## Two generic rules -/

section rules

variable {ι σ : Type} {S : OSpec ι} {I : Impl ι σ w} {C : OCost ι}

/-- **Register frame.** A machine-state fact `F` that only depends on registers `c` never
writes survives `c`. By support congruence (`wpT_congr`) and `Exec.frame_reg`. -/
theorem frame_unwritten {P Q : State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (F : State w → Prop)
    (hF : ∀ s s' : State w, (∀ r, ¬ c.Writes r → s'.regs r = s.regs r) → F s → F s')
    (h : ProbTriple S I C P c Q T D M) :
    ProbTriple S I C (fun s st => P s st ∧ F s) c (fun s st => Q s st ∧ F s) T D M := by
  rintro s σ₀ ⟨hp, hf⟩
  obtain ⟨h1, h2⟩ := h s σ₀ hp
  refine ⟨Eq.trans (wpT_congr fun τ r σ' he => ?_) h1, h2⟩
  have hF' : F r.1 := hF s r.1 (fun x hx => he.frame_reg hx) hf
  simp only [hF', and_true]

/-- **Ghost elimination.** A family of specifications indexed by the initial value `g s st`
of a ghost gives one specification whose post existentially quantifies the ghost. -/
theorem ghost {α : Type} (g : State w → σ → α) {P : State w → σ → Prop}
    {Q : α → State w → σ → Prop} {c : Stmt ι w} {T : ℝ≥0∞} {D M : ℤ}
    (h : ∀ x, ProbTriple S I C (fun s st => P s st ∧ g s st = x) c (Q x) T D M) :
    ProbTriple S I C P c (fun s st => ∃ x, Q x s st) T D M := by
  intro s σ₀ hp
  obtain ⟨h1, h2⟩ := h (g s σ₀) s σ₀ ⟨hp, rfl⟩
  exact ⟨wp_ind_eq_one_mono h1 fun _ _ hq => ⟨⟨_, hq.1⟩, hq.2⟩, h2⟩

end rules

/-- The fact `r3 = r0 ^^^ r1` survives any statement that writes none of `r0`, `r1`, `r3`. -/
theorem xor_frame {ι : Type} (c : Stmt ι w) (h0 : ¬ c.Writes 0) (h1 : ¬ c.Writes 1)
    (h3 : ¬ c.Writes 3) (s s' : State w) (hs : ∀ r, ¬ c.Writes r → s'.regs r = s.regs r)
    (hf : s.regs 3 = s.regs 0 ^^^ s.regs 1) : s'.regs 3 = s'.regs 0 ^^^ s'.regs 1 := by
  rw [hs 0 h0, hs 1 h1, hs 3 h3]; exact hf

/-! ## (1) A tape-only subroutine, proved once -/

/-- Two uniform draws into `r0`, `r1`, and their `xor` into `r3`. -/
def sample2 : Stmt TapeOp w :=
  .seq (.query .rand [0] []) (.seq (.query .rand [1] []) (.bin .xor 3 0 1))

/-- A one-word draw into `d` against the uniform sampler, with nothing to establish. -/
theorem rand_spec (C : OCost TapeOp) (d : Reg) :
    ProbTriple tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) (.query .rand [d] [])
      (fun _ _ => True) (C.query .rand) 0 0 :=
  ProbTriple.query_of_lossless uniformImpl_lossless rfl rfl (List.nodup_singleton d)
    fun _ _ _ _ _ _ _ => trivial

/-- **`sample2` in the tape world**, for every price table: it terminates almost surely,
leaves `r3 = r0 ^^^ r1`, costs two draws and an `xor`, and allocates nothing. -/
theorem sample2_spec (C : OCost TapeOp) :
    ProbTriple tapeSpec (uniformImpl (w := w)) C (fun _ _ => True) sample2
      (fun s _ => s.regs 3 = s.regs 0 ^^^ s.regs 1)
      ((2 * C.query .rand + C.bin .xor : ℕ) : ℝ≥0∞) 0 0 := by
  have hx : Triple tapeSpec C (fun _ => True) (.bin .xor 3 0 1 : Stmt TapeOp w)
      (fun s => s.regs 3 = s.regs 0 ^^^ s.regs 1) (C.bin .xor) 0 0 :=
    fun s _ => ⟨_, _, _, _, .bin, by simp, le_rfl, le_rfl, le_rfl⟩
  have hx' : ProbTriple tapeSpec (uniformImpl (w := w)) C (fun _ _ => True)
      (.bin .xor 3 0 1 : Stmt TapeOp w) (fun s _ => s.regs 3 = s.regs 0 ^^^ s.regs 1)
      (C.bin .xor) 0 0 :=
    (ProbTriple.of_triple (I := uniformImpl) hx fun _ => True).conseq
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ h => h.1) le_rfl le_rfl le_rfl
  have h := (rand_spec C 0).seq ((rand_spec C 1).seq hx')
  refine h.conseq (fun _ _ _ => trivial) (fun _ _ hq => hq)
    (le_of_eq ?_) (by simp) (by simp)
  push_cast; ring

/-! ## (2) A legacy deterministic routine from the main library -/

/-- `swapCode` makes no random draws. -/
theorem swapCode_randomFree : (Caliper.Examples.swapCode (w := w)).RandomFree :=
  ⟨trivial, trivial, trivial⟩

/-- **The legacy spec.** The existing `Caliper.Examples.swapCode_spec`, with its ghost
inputs instantiated per state and framed on `r3` with the old library's `frame_reg`:
`xor`-symmetry keeps `r3 = r0 ^^^ r1` across the swap. A `Caliper.Triple` over the
fixed zero tape, as in the main library. -/
theorem mix_spec (C : CostModel) :
    Caliper.Triple C Caliper.RandomTape.zero
      (fun s => s.regs 3 = s.regs 0 ^^^ s.regs 1) (Caliper.Examples.swapCode (w := w))
      (fun s => s.regs 3 = s.regs 0 ^^^ s.regs 1) (3 * C.mov) 0 0 := by
  intro s hs
  have hw : ¬ (Caliper.Examples.swapCode (w := w)).Writes 3 := by
    simp [Caliper.Examples.swapCode, Caliper.Stmt.Writes]
  obtain ⟨s', t, d, p, he, ⟨⟨h0, h1⟩, h3⟩, ht, hd, hp⟩ :=
    ((Caliper.Examples.swapCode_spec (C := C) (s.regs 0) (s.regs 1)).frame_reg
      (r := 3) (v := s.regs 3) hw) s ⟨⟨rfl, rfl⟩, rfl⟩
  refine ⟨s', t, d, p, he, ?_, ht, hd, hp⟩
  show s'.regs 3 = s'.regs 0 ^^^ s'.regs 1
  rw [h3, h0, h1, hs, BitVec.xor_comm]

/-! ## (3) The game over `TapeOp ⊕ ROIdx` -/

/-- The game's port type: the tape and the random oracle side by side. -/
abbrev G := TapeOp ⊕ ROIdx

/-- The game's interface: one-word RO inputs. -/
abbrev gameSpec : OSpec G := tapeSpec.sum (roSpec 1)

/-- The legacy swap, retyped into the game world. -/
def mix : Stmt G w := Stmt.legacy Caliper.Examples.swapCode swapCode_randomFree

/-- **The game**: sample (tape), mix (legacy), hash `r3` into `r4` (RO). -/
def game : Stmt G w :=
  .seq (sample2.mapO Sum.inl) (.seq mix (.query (.inr .hash) [4] [3]))

/-- The game's price, in the game's own table. -/
def gameTime (C : OCost G) : ℕ :=
  2 * C.query (.inl .rand) + C.bin .xor + 3 * C.mov + C.query (.inr .hash)

/-- The legacy swap in the game world, against any game implementation, with any
hidden-state invariant `R` framed (`Triple.of_legacy`, then `of_triple`). -/
theorem mix_prob {σ : Type} (I : Impl G σ w) (C : OCost G) (R : σ → Prop) :
    ProbTriple gameSpec I C (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ R st) mix
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ R st) (3 * C.mov : ℕ) 0 0 :=
  ProbTriple.of_triple
    (Triple.of_legacy (mix_spec C.toCostModel) swapCode_randomFree gameSpec C rfl) R

/-- The hash step in the RO world: the consistency spec `lazyRO_hash_extends`, with the
`xor` fact framed (`hash` writes only `r4`). -/
theorem hash_spec (C : OCost ROIdx) (T₀ : Table w) :
    ProbTriple (roSpec 1) (lazyRO 1) C
      (fun s T => Table.Extends T₀ T ∧ s.regs 3 = s.regs 0 ^^^ s.regs 1)
      (.query .hash [4] [3])
      (fun s T => (T [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ T) ∧
        s.regs 3 = s.regs 0 ^^^ s.regs 1)
      (C.query .hash) 0 0 :=
  frame_unwritten (fun s => s.regs 3 = s.regs 0 ^^^ s.regs 1)
    (xor_frame (.query ROIdx.hash [4] [3] : Stmt ROIdx w) (by simp [Stmt.Writes])
      (by simp [Stmt.Writes]) (by simp [Stmt.Writes]))
    (lazyRO_hash_extends (w := w) C (dst := 4) (srcs := [3]) rfl (by decide) T₀)

/-- **The worked example (`game_spec`).** From any initial RO table extending `T₀`, the game
terminates almost surely, leaves `r3 = r0 ^^^ r1`, and the RO table maps `[r3]` to `r4` and
still extends `T₀`. The expected time is the sum of the three parts' prices, read off the
game's table, and no memory is allocated.

The proof is three reuses and two `seq`s: the tape spec lifted along `Embed.inl` (framing
the table), the legacy spec through `Triple.of_legacy`/`of_triple`, and the RO consistency
spec lifted along `Embed.inr`. -/
theorem game_spec (C : OCost G) (T₀ : Table w) :
    ProbTriple gameSpec ((uniformImpl (w := w)).sum (lazyRO 1)) C
      (fun _ st => Table.Extends T₀ st.2) game
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
        st.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.2)
      (gameTime C : ℝ≥0∞) 0 0 := by
  -- (1) the tape subroutine, lifted along `Embed.inl`; the RO table is framed
  have h₁ : ProbTriple gameSpec ((uniformImpl (w := w)).sum (lazyRO 1)) C
      (fun _ st => True ∧ Table.Extends T₀ st.2) (sample2.mapO Sum.inl)
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ Table.Extends T₀ st.2)
      ((2 * C.query (.inl .rand) + C.bin .xor : ℕ) : ℝ≥0∞) 0 0 :=
    (sample2_spec (C.comap Sum.inl)).lift (Embed.inl (S₂ := roSpec 1) uniformImpl (lazyRO 1))
      (R := fun st => Table.Extends T₀ st.2) fun _ _ h => h
  -- (2) the legacy routine, with the table framed
  have h₂ := mix_prob ((uniformImpl (w := w)).sum (lazyRO 1)) C
    (fun st => Table.Extends T₀ st.2)
  -- (3) the RO consistency spec, lifted along `Embed.inr`
  have h₃ : ProbTriple gameSpec ((uniformImpl (w := w)).sum (lazyRO 1)) C
      (fun s st => (Table.Extends T₀ st.2 ∧ s.regs 3 = s.regs 0 ^^^ s.regs 1) ∧ True)
      (.query (.inr .hash) [4] [3])
      (fun s st => ((st.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.2) ∧
        s.regs 3 = s.regs 0 ^^^ s.regs 1) ∧ True)
      (C.query (.inr .hash)) 0 0 :=
    (hash_spec (C.comap Sum.inr) T₀).lift (Embed.inr (S₁ := tapeSpec) uniformImpl (lazyRO 1))
      (R := fun _ => True) fun _ _ _ => trivial
  have h₃' := h₃.conseq (P' := fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
      Table.Extends T₀ st.2) (fun _ _ h => ⟨⟨h.2, h.1⟩, trivial⟩) (fun _ _ h => h) le_rfl
    le_rfl le_rfl
  refine (h₁.seq (h₂.seq h₃')).conseq (fun _ _ h => ⟨trivial, h⟩)
    (fun _ _ h => ⟨h.1.2, h.1.1.1, h.1.1.2⟩) (le_of_eq ?_) (by simp) (by simp)
  simp only [gameTime]; push_cast; ring

/-- The design's statement (§10): from any initial table, the RO table maps `[r3]` to
`r4` after the game. -/
theorem game_spec_empty (C : OCost G) :
    ProbTriple gameSpec ((uniformImpl (w := w)).sum (lazyRO 1)) C (fun _ _ => True) game
      (fun s st => st.2 [s.regs 3] = some (s.regs 4)) (gameTime C : ℝ≥0∞) 0 0 :=
  (game_spec C Table.empty).conseq (fun _ st _ => Table.extends_empty st.2)
    (fun _ _ h => h.2.1) le_rfl le_rfl le_rfl

/-! ## (4) The parametric variant: any implementation of the RO interface -/

/-- **The game for any RO implementation** `J` meeting a one-call contract: from `Inv`, one
`hash` of `r3` into `r4`, at the port's price, establishes `Post (r3) (r4)` on `J`'s state.
The proof uses only the generic rules (`lift`, `seq`, `of_triple`, `frame_unwritten`), so
it covers the lazy RO and a real hash function alike. -/
theorem game_param {σ : Type} (J : Impl ROIdx σ w) (Inv : σ → Prop)
    (Post : Word w → Word w → σ → Prop)
    (hJ : ∀ C : OCost ROIdx, ProbTriple (roSpec 1) J C (fun _ st => Inv st)
      (.query .hash [4] [3]) (fun s st => Post (s.regs 3) (s.regs 4) st) (C.query .hash) 0 0)
    (C : OCost G) :
    ProbTriple gameSpec ((uniformImpl (w := w)).sum J) C (fun _ st => Inv st.2) game
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ Post (s.regs 3) (s.regs 4) st.2)
      (gameTime C : ℝ≥0∞) 0 0 := by
  have h₁ := (sample2_spec (C.comap Sum.inl)).lift
    (Embed.inl (S₂ := roSpec 1) uniformImpl J) (R := fun st => Inv st.2) fun _ _ h => h
  have h₂ := mix_prob ((uniformImpl (w := w)).sum J) C (fun st => Inv st.2)
  have hJ' := frame_unwritten (fun s => s.regs 3 = s.regs 0 ^^^ s.regs 1)
    (xor_frame (.query ROIdx.hash [4] [3] : Stmt ROIdx w) (by simp [Stmt.Writes])
      (by simp [Stmt.Writes]) (by simp [Stmt.Writes]))
    (hJ (C.comap Sum.inr))
  have h₃ := hJ'.lift (Embed.inr (S₁ := tapeSpec) uniformImpl J) (R := fun _ => True)
    fun _ _ _ => trivial
  have h₃' : ProbTriple gameSpec ((uniformImpl (w := w)).sum J) C
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ Inv st.2) (.query (.inr .hash) [4] [3])
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ Post (s.regs 3) (s.regs 4) st.2)
      (C.query (.inr .hash)) 0 0 :=
    h₃.conseq (fun _ _ h => ⟨⟨h.2, h.1⟩, trivial⟩) (fun _ _ h => ⟨h.1.2, h.1.1⟩) le_rfl
      le_rfl le_rfl
  refine (h₁.seq (h₂.seq h₃')).conseq (fun _ _ h => ⟨trivial, h⟩) (fun _ _ h => h)
    (le_of_eq ?_) (by simp) (by simp)
  simp only [gameTime, OCost.comap_query, OCost.comap_toCostModel]; push_cast; ring

/-- The lazy RO meets the contract (from the consistency spec `lazyRO_hash_extends`). -/
theorem lazyRO_contract (T₀ : Table w) (C : OCost ROIdx) :
    ProbTriple (roSpec 1) (lazyRO 1) C (fun _ T => Table.Extends T₀ T) (.query .hash [4] [3])
      (fun s T => T [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ T) (C.query .hash) 0 0 :=
  lazyRO_hash_extends (w := w) C (dst := 4) (srcs := [3]) rfl (by decide) T₀

/-- The parametric game at the lazy RO is `game_spec`. -/
theorem game_spec_of_param (C : OCost G) (T₀ : Table w) :
    ProbTriple gameSpec ((uniformImpl (w := w)).sum (lazyRO 1)) C
      (fun _ st => Table.Extends T₀ st.2) game
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
        st.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.2)
      (gameTime C : ℝ≥0∞) 0 0 :=
  game_param (lazyRO 1) (Table.Extends T₀) (fun x y T => T [x] = some y ∧ Table.Extends T₀ T)
    (lazyRO_contract T₀) C

/-- A real hash function meets the contract, from `realHash_consistent` (a ghost input,
eliminated with `ghost`, and the input register framed). -/
theorem realHash_contract (H : List (Word w) → Word w) (C : OCost ROIdx) :
    ProbTriple (roSpec 1) (realHash H).toImpl C (fun _ _ => True) (.query .hash [4] [3])
      (fun s _ => s.regs 4 = H [s.regs 3]) (C.query .hash) 0 0 := by
  have h := ghost (S := roSpec 1) (I := (realHash H).toImpl) (C := C)
    (fun s _ => [s.regs 3]) (P := fun _ _ => True)
    (Q := fun x s _ => s.regs 4 = H x ∧ [s.regs 3] = x) fun x =>
      (frame_unwritten (fun s => [s.regs 3] = x)
        (fun s s' hs hf => by rw [hs 3 (by simp [Stmt.Writes])]; exact hf)
        (realHash_consistent C H (dst := 4) (srcs := [3]) rfl x)).conseq
        (fun _ _ h => ⟨h.2, h.2⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  exact h.conseq (fun _ _ h => h) (fun _ _ ⟨x, h4, h3⟩ => h3 ▸ h4) le_rfl le_rfl le_rfl

/-- **The same game against a real hash function**: `r4 = H [r3]`, with the same price. -/
theorem game_spec_realHash (H : List (Word w) → Word w) (C : OCost G) :
    ProbTriple gameSpec ((uniformImpl (w := w)).sum (realHash H).toImpl) C (fun _ _ => True)
      game (fun s _ => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ s.regs 4 = H [s.regs 3])
      (gameTime C : ℝ≥0∞) 0 0 :=
  game_param (realHash H).toImpl (fun _ => True) (fun x y _ => y = H [x])
    (realHash_contract H) C

/-! ## (5) Reuse in a three-oracle world `(Tape ⊕ RO) ⊕ Adv` -/

section three

variable {μ ν : Type} (S₃ : OSpec μ) (K : Impl μ ν w)

/-- **The tape spec, two levels deep, through `Embed.trans`.** The RO table and the third
oracle's state are both framed; the price is read off the big table as
`C.query (.inl (.inl .rand))`. -/
theorem sample2_spec_three (C : OCost (G ⊕ μ)) (T₀ : Table w) (a₀ : ν) :
    ProbTriple (gameSpec.sum S₃) (((uniformImpl (w := w)).sum (lazyRO 1)).sum K) C
      (fun _ st => st.1.2 = T₀ ∧ st.2 = a₀) (sample2.mapO (Sum.inl ∘ Sum.inl))
      (fun s st => s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧ st.1.2 = T₀ ∧ st.2 = a₀)
      ((2 * C.query (.inl (.inl .rand)) + C.bin .xor : ℕ) : ℝ≥0∞) 0 0 :=
  ((sample2_spec _).lift
    ((Embed.inl (S₂ := roSpec 1) uniformImpl (lazyRO 1)).trans (Embed.inl (S₂ := S₃) _ K))
    (R := fun st => st.1.2 = T₀ ∧ st.2 = a₀) fun _ _ h => h).conseq
    (fun _ _ h => ⟨trivial, h⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

/-- **The whole game in a three-oracle world**: `game_spec`, proved for every table, lifts
along `Embed.inl` with the third oracle's state framed. -/
theorem game_spec_three (C : OCost (G ⊕ μ)) (T₀ : Table w) (a₀ : ν) :
    ProbTriple (gameSpec.sum S₃) (((uniformImpl (w := w)).sum (lazyRO 1)).sum K) C
      (fun _ st => Table.Extends T₀ st.1.2 ∧ st.2 = a₀) (game.mapO Sum.inl)
      (fun s st => (s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
        st.1.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.1.2) ∧ st.2 = a₀)
      (gameTime (C.comap Sum.inl) : ℝ≥0∞) 0 0 :=
  (game_spec (C.comap Sum.inl) T₀).lift
    (Embed.inl (S₂ := S₃) ((uniformImpl (w := w)).sum (lazyRO 1)) K)
    (R := fun st => st.2 = a₀) fun _ _ h => h

/-- The restricted price is the big table's price, definitionally. -/
example (C : OCost (G ⊕ μ)) :
    gameTime (C.comap Sum.inl) = 2 * C.query (.inl (.inl .rand)) + C.bin .xor + 3 * C.mov +
      C.query (.inl (.inr .hash)) := rfl

end three

/-! ## (6) An executable replay -/

/-- A fixed tape for the replay: word `i` is `i + 5`. -/
def demoTape : Caliper.RandomTape 8 := fun i => BitVec.ofNat 8 (i + 5)

/-- The game on the fixed tape and the seeded RO (`DImpl.sum`). The draws are `5` and `6`,
so after the swap `r0 = 6`, `r1 = 5`, and `r3 = 5 ^^^ 6 = 3`. The hash misses and consumes
the first coin, `42`, so `r4 = 42`. The tape cursor ends at `2`, the RO log records
`[3] ↦ 42` with coin `7` left, the transcript has three calls, and the unit-price time is
`2 + 1 + 3 + 1 = 7`. -/
example : (run gameSpec OCost.unit ((tapeD demoTape).sum (lazyROD 1)) 20 game
    (State.init 8) (0, ([], [42, 7]))).map
      (fun r => ((r.1.regs 0).toNat, (r.1.regs 1).toNat, (r.1.regs 3).toNat,
        (r.1.regs 4).toNat, r.2.2.2.1)) =
    some (6, 5, 3, 42, 7) := by
  decide

example : (run gameSpec OCost.unit ((tapeD demoTape).sum (lazyROD 1)) 20 game
    (State.init 8) (0, ([], [42, 7]))).map (fun r => (r.2.1.1, r.2.2.1.length)) =
    some (2, 3) := by
  decide

example : (run gameSpec OCost.unit ((tapeD demoTape).sum (lazyROD 1)) 20 game
    (State.init 8) (0, ([], [42, 7]))).map (fun r => r.2.1.2) =
    some ([([3#8], 42#8)], [7#8]) := by
  decide

end Caliper.Oracle.ROReuse
