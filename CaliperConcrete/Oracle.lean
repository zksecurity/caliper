import CaliperConcrete.Examples
import CaliperExamples.ROReuse

/-!
# A runtime claim for an oracle program

The random-oracle game of `CaliperExamples/ROReuse.lean` (two uniform draws from the tape,
the library swap, one hash of `r3` into `r4`), over the ports `TapeOp ⊕ ROIdx`, claimed
concretely at width 64. The verifier's specification `gameRuntime` fixes the interface
`gameSpec`, the implementation `uniformImpl.sum (lazyRO 1)` (a uniform tape and a lazily sampled
random oracle), the unit cost model, and, for each initial table `T₀`, the precondition (the
RO table extends `T₀`) and the postcondition of `game_spec`, which read the hidden RO table. It
selects the expected time `gameTime .unit` (seven steps) and no buffer growth. `game_spec` is
one `ProbTriple`, so it gives both halves (`Spec.Holds.of_probTriple`).

Ports are written with `Encodable`: `ROIdx` gets the instance below (`hash` is `0`, `program`
is `1`), `TapeOp` has code `0`, and a sum puts `inl a` at `2 * a` and `inr b` at `2 * b + 1`.
So the tape draws are calls to port `0` and the hash is a call to port `1`.
-/

open scoped ENNReal

namespace CaliperConcrete.Oracle

open Caliper CaliperExamples.ROReuse Concrete

/-- The random oracle's ports are codes `0` (`hash`) and `1` (`program`). -/
instance : Encodable ROIdx where
  encode | .hash => 0 | .program => 1
  decode | 0 => some .hash | 1 => some .program | _ => none
  encodek := fun | .hash => rfl | .program => rfl

/-- The game at width 64. -/
abbrev gameProg : Stmt G 64 := game

/-- The verifier's specification: from any RO table extending `T₀`, the game leaves
`r3 = r0 ^^^ r1`, the table maps `[r3]` to `r4` and still extends `T₀`, in expected time
`gameTime .unit`, with no buffer growth. -/
noncomputable def gameRuntime : Spec G 64 where
  S := gameSpec
  C := .unit
  σ := Unit × Table 64
  I := uniformImpl.sum (lazyRO 1)
  Input := Table 64
  Pre T₀ _ st := Table.Extends T₀ st.2
  Post T₀ s st := s.regs 3 = s.regs 0 ^^^ s.regs 1 ∧
    st.2 [s.regs 3] = some (s.regs 4) ∧ Table.Extends T₀ st.2
  time := some fun _ => (gameTime .unit : ℝ≥0∞)
  space := some fun _ => (0, 0)

/-- The game meets `gameRuntime`, from the one triple `game_spec`. -/
theorem gameHolds : gameRuntime.Holds gameProg :=
  Spec.Holds.of_probTriple (T := fun _ => (gameTime .unit : ℝ≥0∞)) (B := fun _ => (0, 0))
    rfl rfl fun T₀ => game_spec .unit T₀

/-- info: `CaliperConcrete.Oracle.gameProg` is written out as `CaliperConcrete.Oracle.gameProg.witness`, digest 0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7 -/
#guard_msgs in
concrete_program gameProg

/-- The claim, as a predicate on the digest. -/
def GameClaim : ℕ → Prop := ConcreteRuntime gameRuntime

theorem gameClaim :
    GameClaim 0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7 :=
  ⟨gameProg.witness, ⟨gameProg, gameProg.witness_eq, gameHolds⟩, by concrete_tree⟩

/-- info: accepted: `CaliperConcrete.Oracle.gameClaim` commits to 0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7 -/
#guard_msgs (substring := true) in
#check_claim gameClaim : GameClaim

-- The tree read back decodes to the game, ports included.
run_elab Sum.readsBack ``gameClaim ``GameClaim (← `(gameProg))

-- Ports are encoded: the commitment is to this program's tree, and the same code with its ports
-- swapped has another digest.
#guard gameProg.tree.digest? = some
  0x9c1860fa3101c1ef70f600d51cc1b9ef3ed42fbb81fe468ffaa7bd33ec6242b7
#guard (game.mapO (Sum.swap : G → ROIdx ⊕ TapeOp) : Stmt _ 64).tree.digest? = some
  0x1915312321bedd12258e70d91b5a40962b5166ce4376f4d21ad7e58c26517b4e

/-- The game with its hash replaced by a call to `program`. -/
def gameProgram : Stmt G 64 :=
  game.mapO (Sum.map id fun | .hash => .program | .program => .hash)

-- Reading back uses the claim's port encoding: under a local instance that numbers the ports
-- the other way, the tree still decodes to the game, and not to `gameProgram`.
section
local instance (priority := high) swapped : Encodable ROIdx where
  encode | .hash => 1 | .program => 0
  decode | 1 => some .hash | 0 => some .program | _ => none
  encodek := fun | .hash => rfl | .program => rfl

run_elab Sum.readsBack ``gameClaim ``GameClaim (← `(gameProg))

/-- error: decodes to another program -/
#guard_msgs in
run_elab Sum.readsBack ``gameClaim ``GameClaim (← `(gameProgram))
end

/-- A consumer of the claim gets the game's tree and one `ProbTriple`, against the specified
implementation, for every initial table. -/
example {D : ℕ} (h : GameClaim D) : ∃ c : Stmt G 64, ConcreteTree c.tree D ∧ ∀ T₀,
    ProbTriple gameSpec (uniformImpl.sum (lazyRO 1)) .unit (gameRuntime.Pre T₀) c
      (gameRuntime.Post T₀) (gameTime .unit : ℝ≥0∞) 0 0 := by
  obtain ⟨c, hd, hc⟩ := h.program
  exact ⟨c, hd, hc.probTriple (T := fun _ => (gameTime .unit : ℝ≥0∞)) (B := fun _ => (0, 0))
    rfl rfl⟩

/-! ## Named oracle programs

A named program of the same port type is a reference in a later program's tree. One of another
port type (the tape subroutine, renamed into the game world with `mapO`) is not a hole: it is
evaluated and written out in place, which is correct but costs its size. -/

/-- The tape subroutine at width 64, named on its own. -/
abbrev sample : Stmt TapeOp 64 := sample2

/-- info: `CaliperConcrete.Oracle.sample` is written out as `CaliperConcrete.Oracle.sample.witness`, digest 0xe6e96daf6ed5ae9a29c9e1cbdb797ef7370dca79ea3e07dd8570860d11bdd5b0 -/
#guard_msgs in
concrete_program sample

/-- Two games around a renamed tape subroutine. -/
def twoGames : Stmt G 64 := gameProg ;; sample.mapO Sum.inl ;; gameProg

/-- info: `CaliperConcrete.Oracle.twoGames` is written out as `CaliperConcrete.Oracle.twoGames.witness`, digest 0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690 -/
#guard_msgs in
concrete_program twoGames

-- `gameProg` is a reference in the tree of `twoGames`; `sample` is written out in place.
run_meta do
  let cs := (← Lean.getConstInfo ``twoGames.witness).value!.getUsedConstants
  unless cs.contains ``gameProg.witness && !cs.contains ``sample.witness do
    throwError "unexpected references: {cs}"

/-- Claims only that a game-world program is written out. -/
def AnyGame : ℕ → Prop := ConcreteProgram (ι := G) (w := 64) fun _ => True

theorem twoGamesClaim :
    AnyGame 0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690 :=
  ⟨twoGames.witness, ⟨twoGames, twoGames.witness_eq, trivial⟩, by concrete_tree⟩

/-- info: accepted: `CaliperConcrete.Oracle.twoGamesClaim` commits to 0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690 -/
#guard_msgs (substring := true) in
#check_claim twoGamesClaim : AnyGame

-- Read back, the named game decoded once; the digest is that of the tree written out in full.
run_elab Sum.readsBack ``twoGamesClaim ``AnyGame (← `(twoGames))
#guard twoGames.tree.digest? = some
  0xfecc7adb3fc13b388ef702a7e91982bddc3536154826452aa30077a2580be690

-- The readback test fails on another program.
/-- error: decodes to another program -/
#guard_msgs in
run_elab Sum.readsBack ``twoGamesClaim ``AnyGame (← `((gameProg ;; gameProg)))

end CaliperConcrete.Oracle
