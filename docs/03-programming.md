# Programming Caliper

[Documentation](00-overview.md)

## Executable

`run S C H fuel c s st` is a fuel-based reference interpreter against a deterministic oracle implementation `H` with hidden state `st`.
It returns the final state, the final hidden state, the transcript of calls, and the costs.
`run_sound` proves anything it returns is a genuine `Exec` derivation with the same transcript and costs, and that `H` replays that transcript to the returned hidden state, so `#eval` numbers are instances of the proved bounds (the examples check this with `#guard_msgs`).
Query-free code runs in the oracle-free world `run OSpec.empty C DImpl.abort …`; a fixed tape is the implementation `tapeD tape` ([Randomness](06-randomness.md)).

`run` is a reference semantics, not a performance-realizing implementation.
Its `State` maps registers and buffer names through Lean functions, so every `setReg` stacks another closure and lookups walk the chain; the interpreter's own wall-clock time and heap usage are unrelated to the abstract cost `t` and profile `(d, p)` it computes.
The implementation `H` is a Lean function, and its own work is not part of the abstract cost: every call costs one unit ([Oracles](07-oracles.md)).
A performant runner would be a separate artifact with its own refinement proof against `Exec`.

## Builder Definitions

The builder accumulates instructions and supplies fresh names.
Its state and expression types are defined in [Builder.lean](../Caliper/Builder.lean):

```lean
structure BuildState (ι : Type) (w : ℕ) where
  nextReg : ℕ := 0
  nextBuf : ℕ := 0
  code : List (Stmt ι w) := []

def Build (ι : Type) (w : ℕ) (α : Type) := BuildState ι w → α × BuildState ι w

inductive Exp (w : ℕ) where
  | reg (r : Reg)
  | lit (v : Word w)
  | un (op : UnOp) (e : Exp w)
  | bin (op : BinOp) (a b : Exp w)

structure Buf (w : ℕ) where
  id : BufId
deriving Repr
```

These are source excerpts from namespace `Caliper`.
`Build ι w α` returns an ordinary Lean value of type `α` together with updated builder state; `ι` is the oracle type of the emitted code (`Build.query` emits an oracle call, `Build.rand` a tape draw).
`Buf w` wraps a buffer name; it contains neither a pointer nor runtime data.

## Ergonomics

Programs can be written against the raw constructors (assembly-flavoured, what proofs are stated over) or through `Builder.lean`: a monad with `freshReg`/`freshBuf`, compound expressions (`x + y * z` compiling through fresh temporaries), `while_`/`if_`, and subroutines as ordinary Lean functions.
`freshReg` is a pure name counter: naming a register emits no code and costs nothing, and the register file's footprint is the statically inferred live peak, so there is no scoping ceremony and no lifetime to declare.
At the surface, buffers are the newtype `Buf w`, obtained by convention from `Mem.alloc` (dynamic length) or `Mem.allocI` (immediate length, statically priced) (its constructor is public), both emitting a reset (`memResizeI b 0`) followed by a resize, so they always yield an all-zero buffer of the requested length; reads, writes, length, resize and free are methods on the handle (`b.load i`, `b.store i e`, `b.len`, `b.resize n`, `b.resizeI n`, `b.free`).
There is no push: incremental filling keeps its own index in a register.
`b.resize`/`b.resizeI` are the non-resetting primitives: a resize is a realloc and keeps the contents that fit (new words read 0), and `b.free` (a resize to 0) resets a buffer.
In the core both `Reg` and `BufId` are `ℕ` (numeral-friendly proof goals), so the wrapper is what stops a buffer handle being confused with a register or an index.
Builder output is checked equal to the hand-written core syntax in the examples, so the sugar adds nothing to the trusted surface.
Subroutine *specs* are ordinary Lean theorems about the generated code (`SumBuf.spec`), reused at every call site.

Consider summing a buffer.
We allocate names for the accumulator, index, and length, then emit a loop.
This is `sumB` from [Examples.lean](../Caliper/Examples.lean), with imports and a separate namespace so the block can be checked on its own.
It calls no oracle, so it is generic in the oracle type `ι`:

```lean
import Caliper.Builder

open Caliper Caliper.Build

namespace Documentation

variable {ι : Type} {w : ℕ}

def sumB (xs : Buf w) : Build ι w Reg := do
  let acc ← var 0
  let i ← var 0
  let n ← xs.len
  while_ (var (i .< n)) do
    let tmp ← xs.load i
    acc <~ (acc : Exp w) + tmp
    i <~ (i : Exp w) + 1
  return acc

end Documentation
```

Generated programs are inspectable through the pretty-printer (`Stmt.render`, `Render.lean`), which prints the machine's assembly dialect: memory instructions carry the `mem.` qualifier, since Lean identifiers cannot contain dots, and `whileNZ` prints as a `loop { … }` whose guard ends in `bifz r<c>` (break-if-zero on the verdict register).
An oracle call prints answer registers first, then the oracle and its argument registers, e.g. `r4, r5 ← H(r0, r1)`; oracles print through a supplied printer (`Stmt.renderWith`) or their `ToString` instance, so a tape draw prints as `r7 ← rand()`.
The hand-written buffer-summing program `SumBuf.code` renders as follows, pinned in `Examples.lean` by `#guard_msgs`; the builder version `sumB` emits exactly this program:

```text
imm   r0, 0
imm   r1, 0
mem.len   r2, b0
loop {
  ult  r3, r1, r2
  bifz r3
  mem.load  r4, b0[r1]
  add  r0, r0, r4
  imm   r5, 1
  add  r1, r1, r5
}
```

## Fixed 64-Bit Surface (`Caliper64`)

The core stays generic in the word size `w`, but for practical use `w = 64`, the word size of the intended backends.
`W64.lean` provides the namespace `Caliper64`: reducible `abbrev`s fixing `w := 64` for the types and entry points a program or spec author touches (`Word`, `RandomTape`, `RandomTape.zero`, `Stmt`, `State`, `State.init`, `Transcript`, `Stmt.rand`, `Exec`, `DImpl`, `Impl`, `run`, `tapeD`, `uniformPMF`, `uniformImpl`, `runTimePMF`, `Triple`, `TimeTriple`, `SpaceTriple`, `TripleD`, `ProbTriple`, `ProbTripleE`, `Build`, `Exp`, `Buf`, `build`).
Import `Caliper.W64` and write against `Caliper64`; because the abbreviations are reducible, every generic theorem and proof rule applies definitionally.
Names that infer `w` from their arguments (the `Build` combinators, the `Triple` rules, `CostModel`, `Reg`, `BufId`, `OSpec`, `tapeSpec`) are used from `Caliper` unchanged.

Statements are oracle-parametric: `Stmt ι` calls the oracles `ι`.
The oracle type defaults to the tape world `TapeOp`, so a bare `Stmt` is a program whose only oracle is the tape oracle `rand`.
Code that calls no oracle, or is generic in its oracles, is written at `Stmt ι` for a variable `ι`; a draw `Stmt.rand d` works at any `ι` with `[HasTape ι]`.

For example, these definitions in namespace `Caliper64` simply fix the word width:

```lean
abbrev Word := Caliper.Word 64
abbrev Stmt (ι : Type := TapeOp) := Caliper.Stmt ι 64
abbrev Triple {ι : Type} (S : OSpec ι) := Caliper.Triple (w := 64) S
abbrev Build (ι : Type := TapeOp) := Caliper.Build ι 64
abbrev build {ι α : Type} (m : Build ι α) : α × Stmt ι := Caliper.Build.build m
```

The full list is in [W64.lean](../Caliper/W64.lean).

## A Program and Its Proof

We can see the entire pipeline on $3 + 4$: build the program, identify its instructions, prove its result and cost, and check the reference interpreter.
The program calls no oracle, so it is written at every oracle type `ι`, its `Triple` holds against every interface `S`, and the interpreter runs it in the oracle-free world (`OSpec.empty`, `DImpl.abort`).
The last three declarations use the default tape world: `coin` draws a word and keeps its low bit, the draw rule `ProbTriple.rand` gives a draw time 1 under the uniform law, and the fixed tape `i ↦ i + 5` replays `coin` deterministically, advancing the cursor once.
The following runnable example is the demo at the end of [W64.lean](../Caliper/W64.lean), with the file's `open` line, in its own namespace:

```lean
import Caliper.W64

namespace Caliper64.Documentation

open Caliper (TapeOp OSpec HasTape)

open Caliper (tapeSpec)
open Caliper.Build (var)

def sum34 {ι : Type} : ℕ × Stmt ι := build do
  let x ← var 3
  let y ← var 4
  var ((x : Exp) + y)

example {ι : Type} : (sum34 (ι := ι)).2 = (.imm 0 3 ;; .imm 1 4 ;; .bin .add 2 0 1) := rfl

example {ι : Type} (S : OSpec ι) :
    Triple S .unit (fun _ => True) (sum34 (ι := ι)).2
      (fun s => s.regs (sum34 (ι := ι)).1 = 7) 3 0 0 := by
  intro s _
  refine ⟨_, _, _, _, .seq .imm (.seq .imm .bin), ?_, ?_, ?_, ?_⟩
  · simp [show (sum34 (ι := ι)).1 = 2 from rfl, Caliper.State.setReg]
  · decide
  · simp
  · simp

example : (run OSpec.empty .unit Caliper.DImpl.abort 20 (sum34 (ι := Empty)).2 State.init ()).map
    (fun r => r.1.regs (sum34 (ι := Empty)).1) = some 7 := rfl

def coin : Stmt := .rand 0 ;; .imm 2 1 ;; .bin .and 1 0 2

example : ProbTriple tapeSpec uniformImpl .unit (fun _ _ => True) (Stmt.rand 0)
    (fun _ _ => True) 1 0 0 :=
  Caliper.ProbTriple.rand fun _ _ _ => trivial

example : (run tapeSpec .unit (tapeD fun i => BitVec.ofNat 64 (i + 5)) 10 coin State.init 0).map
    (fun (s, pos, _, t, _) => (s.regs 1, pos, t)) = some (1, 1, 3) := rfl

end Caliper64.Documentation
```

The bounds `3 0 0` mean at most three time units, zero net buffer growth, and zero peak buffer growth.
They do not say the program uses zero memory: its registers count in [SpaceBound](02-memory.md#the-static-register-metric-in-brief).
