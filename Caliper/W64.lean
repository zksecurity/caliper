import Caliper.ProbTriple
import Caliper.Uniform
import Caliper.Builder

/-!
# Caliper at word size 64

The Caliper core is generic over the word size `w`, but in practice, and for every
intended backend, the word size is 64. This file is the surface
programs and specs should be written against: reducible `abbrev`s fixing `w := 64`,
so that

* user code never mentions `w`, and
* every generic theorem still applies *definitionally*, nothing being redefined or
  restated; `Caliper64.Stmt ι` *is* `Caliper.Stmt ι 64` up to `rfl`.

## The oracle type

Statements are oracle-parametric: `Caliper64.Stmt ι` calls the oracles `ι`. The oracle type
is an optional parameter defaulting to the **tape world** `TapeOp`, whose single oracle
`rand` returns one uniform word: a bare `Stmt` is `Stmt TapeOp`, the old randomized
machine. Deterministic code and code generic in its oracles are written at `Stmt ι` for a
variable `ι`; a draw is `Stmt.rand d` at any `ι` with `[HasTape ι]`. Interfaces `S`,
implementations and cost models are passed explicitly as in the generic library; for the
tape world they are `tapeSpec`, `uniformImpl` (the uniform word law) and `tapeD tape`
(replay of a fixed tape, the hidden state being the cursor).

Only names where a user would otherwise write `(w := 64)` or a `w`-annotated type
are covered. Everything that infers `w` from its arguments (the `Build` combinators,
the `Buf` methods, the `Triple` rules, `CostModel`, `Reg`, `BufId`, `OSpec`, `tapeSpec`)
is used directly from the `Caliper` namespace.

The demo at the end writes a small program, proves a `Triple` about it entirely through
`Caliper64` names, and draws from the tape both under the uniform law and against a
fixed tape.
-/

namespace Caliper64

open Caliper (TapeOp OSpec HasTape)

/-! ## Types -/

/-- 64-bit machine words. -/
abbrev Word := Caliper.Word 64

/-- Infinite tapes of 64-bit words, for replaying the tape oracle deterministically. -/
abbrev RandomTape := Caliper.RandomTape 64

/-- The all-zero tape. -/
abbrev RandomTape.zero : RandomTape := Caliper.RandomTape.zero

/-- Statements over 64-bit words calling the oracles `ι`; by default the tape world. -/
abbrev Stmt (ι : Type := TapeOp) := Caliper.Stmt ι 64

/-- Machine state with 64-bit registers and buffers. -/
abbrev State := Caliper.State 64

/-- The initial state: all registers zero, all buffers empty and unallocated. -/
abbrev State.init : State := Caliper.State.init 64

/-- Oracle transcripts over 64-bit words: each call's oracle, argument and answer words. -/
abbrev Transcript (ι : Type := TapeOp) := Caliper.Transcript ι 64

/-- One tape draw into register `d`, at any oracle type that has a tape oracle. -/
abbrev Stmt.rand {ι : Type} [HasTape ι] (d : Caliper.Reg) : Stmt ι := Caliper.Stmt.rand d

/-! ## Semantics -/

/-- Cost semantics at word size 64: `Exec S C c s τ s' t d p`. -/
abbrev Exec {ι : Type} (S : OSpec ι) := Caliper.Exec (w := 64) S

/-- Deterministic oracle implementations with hidden state `σ`. -/
abbrev DImpl (ι σ : Type) := Caliper.DImpl ι σ 64

/-- Probabilistic oracle implementations with hidden state `σ`. -/
abbrev Impl (ι σ : Type) := Caliper.Impl ι σ 64

/-- The reference interpreter at word size 64: `run S C H fuel c s st`. -/
abbrev run {ι σ : Type} (S : OSpec ι) (C : Caliper.CostModel) (H : DImpl ι σ) :=
  Caliper.run S C H

/-- Replay of a fixed tape: answers the tape oracle from the cursor, then advances it. -/
abbrev tapeD (tape : RandomTape) : DImpl TapeOp ℕ := Caliper.tapeD tape

/-- The uniform law on 64-bit words. -/
noncomputable abbrev uniformPMF : PMF Word := Caliper.uniformPMF 64

/-- The tape oracle answered by a fresh uniform word at each call. -/
noncomputable abbrev uniformImpl : Impl TapeOp Unit := Caliper.uniformImpl

/-- Unconditional runtime distribution, including mass at infinity. -/
noncomputable abbrev runTimePMF {ι σ : Type} (S : OSpec ι) (I : Impl ι σ) :=
  Caliper.runTimePMF S I

/-! ## Program logic -/

/-- Total-correctness triple with time, net-memory and peak-memory bounds. -/
abbrev Triple {ι : Type} (S : OSpec ι) := Caliper.Triple (w := 64) S

/-- Time-only total-correctness triple. -/
abbrev TimeTriple {ι : Type} (S : OSpec ι) := Caliper.TimeTriple (w := 64) S

/-- Space-only total-correctness triple. -/
abbrev SpaceTriple {ι : Type} (S : OSpec ι) := Caliper.SpaceTriple (w := 64) S

/-- Total-correctness triple against a deterministic implementation. -/
abbrev TripleD {ι σ : Type} (S : OSpec ι) (C : Caliper.CostModel) (H : DImpl ι σ) :=
  Caliper.TripleD S C H

/-- Almost-sure correctness with expected time and memory bounds. -/
abbrev ProbTriple {ι σ : Type} (S : OSpec ι) (I : Impl ι σ) := Caliper.ProbTriple S I

/-- The expectation-transformer form of `ProbTriple`. -/
abbrev ProbTripleE {ι σ : Type} (S : OSpec ι) (I : Impl ι σ) := Caliper.ProbTripleE S I

/-! ## Surface syntax -/

/-- The program-builder monad at word size 64; by default in the tape world. -/
abbrev Build (ι : Type := TapeOp) := Caliper.Build ι 64

/-- Expressions over 64-bit words. -/
abbrev Exp := Caliper.Exp 64

/-- Typed handle to a buffer of 64-bit words. -/
abbrev Buf := Caliper.Buf 64

/-- Run a builder to completion, returning its result and the generated program. -/
abbrev build {ι α : Type} (m : Build ι α) : α × Stmt ι := Caliper.Build.build m

/-! ## Demo: `w` never appears

A small program through the surface syntax, its generated code, one `Triple` about
it, and an interpreter run, all stated purely in `Caliper64` names. Because the
abbreviations are reducible, the generic rules apply as-is. -/

namespace Demo

open Caliper (tapeSpec)
open Caliper.Build (var)

/-- `x ← 3; y ← 4; r ← x + y`: the result register together with the generated
program. `var` names its register with a counter; register lifetimes are inferred
statically (`Stmt.regPeak`, `Liveness.lean`). The program calls no oracle, so it is
written at every oracle type `ι`. -/
def sum34 {ι : Type} : ℕ × Stmt ι := build do
  let x ← var 3
  let y ← var 4
  var ((x : Exp) + y)

/-- The builder emitted exactly the three-instruction sum. -/
example {ι : Type} : (sum34 (ι := ι)).2 = (.imm 0 3 ;; .imm 1 4 ;; .bin .add 2 0 1) := rfl

/-- The sum lands in the result register within 3 unit-cost instructions,
touching no buffer memory (the dynamic profile is buffers-only), against every
interface `S`. -/
example {ι : Type} (S : OSpec ι) :
    Triple S .unit (fun _ => True) (sum34 (ι := ι)).2
      (fun s => s.regs (sum34 (ι := ι)).1 = 7) 3 0 0 := by
  intro s _
  refine ⟨_, _, _, _, .seq .imm (.seq .imm .bin), ?_, ?_, ?_, ?_⟩
  · simp [show (sum34 (ι := ι)).1 = 2 from rfl, Caliper.State.setReg]
  · decide
  · simp
  · simp

/-- The reference interpreter agrees, in the oracle-free world (`DImpl.abort`). -/
example : (run OSpec.empty .unit Caliper.DImpl.abort 20 (sum34 (ι := Empty)).2 State.init ()).map
    (fun r => r.1.regs (sum34 (ι := Empty)).1) = some 7 := rfl

/-- A coin from the low bit of a draw, in the default tape world: `Stmt` is `Stmt TapeOp`. -/
def coin : Stmt := .rand 0 ;; .imm 2 1 ;; .bin .and 1 0 2

/-- Under the uniform law, a draw lands some word in its register at time 1. -/
example : ProbTriple tapeSpec uniformImpl .unit (fun _ _ => True) (Stmt.rand 0)
    (fun _ _ => True) 1 0 0 :=
  Caliper.ProbTriple.rand fun _ _ _ => trivial

/-- Against a fixed tape the run is deterministic and the cursor advances once. -/
example : (run tapeSpec .unit (tapeD fun i => BitVec.ofNat 64 (i + 5)) 10 coin State.init 0).map
    (fun (s, pos, _, t, _) => (s.regs 1, pos, t)) = some (1, 1, 3) := rfl

end Demo

end Caliper64
