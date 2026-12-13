import CaliperVCVio.Lift
import CaliperVCVio.Tape
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.RunIO

/-!
# Worked example: one oracle, two proofs

The user's oracle is a 2-to-1 compression function `CompSpec w := Word w × Word w →ₒ Word w`,
and it is **VCVio's own lazy random oracle** `(CompSpec w).randomOracle`: nothing
oracle-specific lives in Caliper or in the bridge. It is written once, as a VCVio handler, and
used in two proofs about the same Caliper program `prog` (hash the same pair twice):

1. **Caliper**: `prog_spec`, a `ProbTriple` against `roImpl := compW.toImpl (liftOpt ro)`: `prog`
   terminates almost surely, in expected (indeed worst-case) time `2`, with no memory.
2. **VCVio**: `prog_success` (as a `𝒟[·]`-expectation) and `prog_success_pr` (in VCVio's
   `Pr{…}[…]` notation), statements about the program's denotation simulated by the very same
   handler: the clock-`2` run succeeds with probability one. They are derived from (1) by
   adequacy (`adequacy_evalDist_fuel`, `prEvent_success`). `prog_success_markov` reads (1)'s
   *expected-time* bound in VCVio: for every clock `B`, success has probability at least
   `1 - 2/(B+1)` (`ProbTriple.prEvent_success`). `prog_queryBound`: the typed denotation makes
   at most `2` random-oracle queries on every path, for free from the clock.

A second, user-written stateful oracle (a counter) is put next to the random oracle with
`sumWords`; on the Caliper side the pair is `Impl.sum` (`world_eq`), and the composite game
runs inside VCVio (`#eval`, its deterministic parts checked with `#guard_msgs`).
-/

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

namespace CaliperVCVio.Example

open Caliper CaliperVCVio

variable {w : ℕ}

/-! ## The user's oracle, once -/

/-- A 2-to-1 compression function on words, as a typed VCVio oracle. -/
abbrev CompSpec (w : ℕ) : OracleSpec (Word w × Word w) := (Word w × Word w) →ₒ Word w

/-- Two words in two words. -/
def pairCodec : Codec (Word w × Word w) w 2 where
  enc p := ⟨[p.1, p.2], rfl⟩
  dec v := match v with
    | ⟨[a, b], _⟩ => some (a, b)
  dec_enc _ := rfl

/-- One word in one word. -/
def wordCodec : Codec (Word w) w 1 where
  enc a := ⟨[a], rfl⟩
  dec v := match v with
    | ⟨[a], _⟩ => some a
  dec_enc _ := rfl

/-- The word interface of the compression oracle: one oracle, `2 → 1`. -/
def compW : WordIface (CompSpec w) (oneOracle 2 1) w := WordIface.single pairCodec wordCodec

/-- **The oracle, written once: VCVio's lazy random oracle.** -/
abbrev ro (w : ℕ) := (CompSpec w).randomOracle

/-- **The same oracle as a Caliper implementation.** -/
noncomputable def roImpl : Impl Unit (CompSpec w).QueryCache w := compW.toImpl (liftOpt (ro w))

/-- The pair parser is total. -/
def pairT (q : (oneOracle 2 1).Q w) : Word w × Word w := (q.2.head, q.2.tail.head)

theorem compW_parse (q : (oneOracle 2 1).Q w) : compW.parse q = some (pairT q) := by
  obtain ⟨_, ⟨l, hl⟩⟩ := q
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp [oneOracle] at hl
  · simp [oneOracle] at hl
  · rfl
  · simp [oneOracle] at hl

theorem roImpl_lossless : (roImpl (w := w)).Lossless (oneOracle 2 1) :=
  compW.toImpl_liftOpt_lossless pairT compW_parse _

/-! ## The program and its Caliper proof -/

/-- Hash registers `1, 2` into register `3`, then again into register `4`. -/
def prog : Stmt Unit w := .seq (.query () [3] [1, 2]) (.query () [4] [1, 2])

theorem prog_straight : (prog (w := w)).Straight := ⟨trivial, trivial⟩

/-- **Caliper proof**: against the random oracle, `prog` terminates almost surely in expected
time `2` (each call costs exactly `1`), using no memory. -/
theorem prog_spec (C : CostModel) :
    ProbTriple (oneOracle 2 1) roImpl C (fun _ _ => True) (prog (w := w)) (fun _ _ => True) 2 0 0 := by
  have h1 : ProbTriple (oneOracle 2 1) roImpl C (fun _ _ => True)
      (.query () [3] [1, 2] : Stmt Unit w) (fun _ _ => True) 1 0 0 :=
    ProbTriple.query_of_lossless roImpl_lossless rfl rfl (by simp)
      (fun _ _ _ _ _ _ _ => trivial)
  have h2 : ProbTriple (oneOracle 2 1) roImpl C (fun _ _ => True)
      (.query () [4] [1, 2] : Stmt Unit w) (fun _ _ => True) 1 0 0 :=
    ProbTriple.query_of_lossless roImpl_lossless rfl rfl (by simp)
      (fun _ _ _ _ _ _ _ => trivial)
  refine (h1.seq h2).conseq (fun _ _ h => h) (fun _ _ h => h) ?_ (by simp) (by simp)
  norm_num

/-! ## The same program, in VCVio -/

/-- **The program as a VCVio computation**, simulated by VCVio's own random oracle. -/
def progRun (n B : ℕ) (cache : (CompSpec w).QueryCache) :
    ProbComp (Option (Option (Res Unit w) × (CompSpec w).QueryCache)) :=
  runVCV (oneOracle 2 1) (compW.impl (liftOpt (ro w)))
    (denote (oneOracle 2 1) CostModel.unit n B prog (State.init w)) cache

noncomputable instance instMSOut :
    MeasurableSpace (Option (Option (Res Unit w) × (CompSpec w).QueryCache)) := ⊤

instance instDMSOut :
    DiscreteMeasurableSpace (Option (Option (Res Unit w) × (CompSpec w).QueryCache)) :=
  inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

/-- **VCVio statement**: for every initial random-oracle cache, the clock-`2` run of `prog`
under VCVio's `randomOracle` succeeds with probability one (as a `𝒟`-expectation). Derived from
the Caliper `ProbTriple` through adequacy. -/
theorem prog_success (cache : (CompSpec w).QueryCache) {n : ℕ} (hn : 4 ≤ n) :
    ∫⁻ x, obs (fun _ _ _ => 1) x ∂𝒟[progRun n 2 cache] = 1 := by
  unfold progRun
  rw [adequacy_evalDist_fuel (by decide) _ 2 prog (State.init w) cache _ (by simpa [prog,
    Stmt.depth] using hn)]
  -- every terminating run of the straight-line program takes exactly time 2
  have hmass := ((prog_spec (w := w) CostModel.unit) (State.init w) cache trivial).1
  refine le_antisymm (wpT_le_one fun _ _ _ => by simpa using ind_le_one _) ?_
  refine le_trans (le_of_eq hmass.symm) (wpT_mono_support fun τ r σ' he _ => ?_)
  have ht : r.2.1 = 2 := by
    have := he.straight_time_eq prog_straight
    simpa [prog, Stmt.staticTime] using this
  simpa [ht] using ind_le_one _

/-- **The same statement in VCVio's event notation**: `Pr{…}[…]` of success is `1`. -/
theorem prog_success_pr (cache : (CompSpec w).QueryCache) {n : ℕ} (hn : 4 ≤ n) :
    Pr{let x ← progRun n 2 cache}[Succeeds (fun _ _ _ => True) x] = 1 := by
  unfold progRun
  rw [prEvent_success (by decide) _ 2 prog (State.init w) cache _
    (by simpa [prog, Stmt.depth] using hn)]
  have hmass := ((prog_spec (w := w) CostModel.unit) (State.init w) cache trivial).1
  refine le_antisymm (wpT_le_one fun _ _ _ => by simpa using ind_le_one _) ?_
  refine le_trans (le_of_eq hmass.symm) (wpT_mono_support fun τ r σ' he _ => ?_)
  have ht : r.2.1 = 2 := by
    have := he.straight_time_eq prog_straight
    simpa [prog, Stmt.staticTime] using this
  simpa [ht] using ind_le_one _

/-- **The expected-time bound itself, read in VCVio.** From `prog_spec` alone (expected time
`2`, no worst-case reasoning), Markov truncation: for every clock `B`, the clock-`B` run of
`prog` under VCVio's random oracle succeeds with VCVio probability at least `1 - 2/(B+1)`. -/
theorem prog_success_markov (cache : (CompSpec w).QueryCache) (B : ℕ) {n : ℕ} (hn : B + 2 ≤ n) :
    1 - ((B + 1 : ℕ) : ℝ≥0∞)⁻¹ * 2 ≤
      Pr{let x ← progRun n B cache}[Succeeds (fun _ _ _ => True) x] :=
  (prog_spec (w := w) CostModel.unit).prEvent_success (by decide) trivial B
    (by simp only [prog, Stmt.depth]; omega)

/-- **Query bound for free**: the typed VCVio adversary (the decoded denotation) makes at most
`2` random-oracle queries on every path. -/
theorem prog_queryBound (n : ℕ) :
    IsTotalQueryBound (compW.decode (denote (oneOracle 2 1) CostModel.unit n 2 (prog (w := w))
      (State.init w))).run 2 :=
  compW.decode_denote_isTotalQueryBound CostModel.unit n 2 prog (State.init w)

/-! ## Two oracles side by side: the random oracle and a user counter -/

/-- A user-defined stateful oracle: a counter that answers its call number (mod `2^w`). -/
def counterSpec (w : ℕ) : OracleSpec Unit := Unit →ₒ Word w

def counterHandler : QueryImpl (counterSpec w) (StateT ℕ ProbComp) :=
  fun () => do let n ← get; set (n + 1); return BitVec.ofNat w n

def unitCodec : Codec Unit w 0 where
  enc _ := ⟨[], rfl⟩
  dec _ := some ()
  dec_enc _ := rfl

def counterW : WordIface (counterSpec w) (oneOracle 0 1) w := WordIface.single unitCodec wordCodec

noncomputable def counterImpl : Impl Unit ℕ w := counterW.toImpl (liftOpt counterHandler)

/-- The interface of the game: the compression RO on the left, the counter on the right. -/
abbrev gameS : OSpec (Unit ⊕ Unit) := (oneOracle 2 1).sum (oneOracle 0 1)

/-- The word interface of the game, from the two oracles' word interfaces (`WordIface.sum`):
VCVio's `CompSpec w + counterSpec w` on Caliper's `gameS`. -/
def gameW : WordIface (CompSpec w + counterSpec w) gameS w := compW.sum counterW

/-- The game's word-level handler: VCVio's `randomOracle` and the user's counter. -/
def gameHandler : QueryImpl (gameS.toSpec w)
    (StateT ((CompSpec w).QueryCache × ℕ) (OptionT ProbComp)) :=
  sumWords (compW.impl (liftOpt (ro w))) (counterW.impl (liftOpt counterHandler))

/-- **The game world as a Caliper implementation** is the sum of the two. -/
theorem world_eq : ofHandler gameS (gameHandler (w := w)) = roImpl.sum counterImpl :=
  ofHandler_sumWords _ _

/-- Hash two counter values. -/
def game : Stmt (Unit ⊕ Unit) w :=
  .seq (.query (.inr ()) [1] []) (.seq (.query (.inr ()) [2] []) (.query (.inl ()) [3] [1, 2]))

/-- The game as a VCVio computation. -/
def gameVCV (B : ℕ) :
    ProbComp (Option (Option (Res (Unit ⊕ Unit) w) × ((CompSpec w).QueryCache × ℕ))) :=
  runVCV gameS gameHandler (denote gameS CostModel.unit 10 B game (State.init w)) (∅, 7)

/-- Read back register 3 (the hash of the two counter values) and the counter. -/
def gameOut (B : ℕ) : ProbComp (Option (Word 8 × ℕ)) :=
  (fun r => match r with
    | some (some (_, out), _, n) => some (out.1.regs 3, n)
    | _ => none) <$> gameVCV (w := 8) B

-- Caliper code executed inside VCVio, against VCVio's random oracle: `some (h, 9)` with a
-- uniformly random `h` when the clock allows the three calls, `none` when it does not. The
-- deterministic parts are checked; the random hash is printed.
/-- info: none -/
#guard_msgs in
#eval (gameOut 2).runIO
/-- info: some 9 -/
#guard_msgs in
#eval (Option.map Prod.snd <$> gameOut 3).runIO
#eval (gameOut 3).runIO

end CaliperVCVio.Example
