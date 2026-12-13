# Machine Model

[Documentation](00-overview.md)

Words have a fixed width $w$; register and buffer names are natural numbers.
The names occur in the program syntax, so we know which registers and buffers a program can use before running it.
The basic definitions in [Core.lean](../Caliper/Core.lean) are:

```lean
abbrev Reg := ℕ

abbrev BufId := ℕ

abbrev Word (w : ℕ) := BitVec w
```

The Lean blocks in this chapter are source excerpts from namespace `Caliper`; comments are omitted.
They use the surrounding word-width parameter `w` where it is implicit.

## Buffers Instead of a RAM

The machine has an unbounded supply of named, independent buffers rather than one flat address space.
Aliasing is impossible by construction: buffer names are part of the *syntax*, never runtime values, so "these two data structures don't overlap" is `b₁ ≠ b₂` on `ℕ`, which is decidable.
The separation theory is the one-line lemma `bufs_setBuf_ne`, and the frame rules (`Triple.frame_reg` / `Triple.frame_buf`) have syntactic, decidable side conditions (`Stmt.Writes` / `Stmt.Touches`, closed by `simp`).
Example 5 (`SumTwo`) composes two subroutine calls this way; no state-separation proofs appear anywhere.

Buffer *lengths* are fully dynamic; only the set of buffer names is static, and the builder allocates names automatically.

## State and Instructions

A state records register values and buffer contents:

```lean
structure State (w : ℕ) where
  regs : Reg → Word w
  bufs : BufId → Array (Word w)

def State.init (w : ℕ) : State w where
  regs _ := 0
  bufs _ := #[]
```

A buffer is a zero-initialised array of words whose length is its only size: there is no separate capacity, and no reserved-but-unreadable state.
Every word below the length is readable and writable, and a freshly allocated word reads 0.
There is no tape and no cursor in the state.
All input comes from oracle calls, and whatever state an oracle keeps (a tape cursor, a random-oracle table) lives in the hidden state of its implementation, outside the machine (see [Oracles](07-oracles.md)).

The statement type is parametric in the oracle type `ι` of the oracle interface it calls, and is small enough to read directly:

```lean
inductive Stmt (ι : Type) (w : ℕ) where
  | skip
  | seq (c₁ c₂ : Stmt ι w)
  | imm (d : Reg) (v : Word w)
  | query (o : ι) (dsts args : List Reg)
  | mov (d a : Reg)
  | un (op : UnOp) (d a : Reg)
  | bin (op : BinOp) (d a b : Reg)
  | memResize (b : BufId) (n : Reg)
  | memResizeI (b : BufId) (n : Word w)
  | memLen (d : Reg) (b : BufId)
  | memLoad (d : Reg) (b : BufId) (i : Reg)
  | memStore (b : BufId) (i src : Reg)
  | ifNZ (c : Reg) (thn els : Stmt ι w)
  | whileNZ (guard : Stmt ι w) (c : Reg) (body : Stmt ι w)
deriving Repr, Inhabited, BEq, DecidableEq
```

`query o dsts args` sends the words in registers `args` to oracle `o` and writes the answer words into `dsts`; an interface `S : OSpec ι` fixes each oracle's argument and answer arity.
A random draw is one call to the tape oracle: `Stmt.rand d` is `.query HasTape.tape [d] []`, and the tape world is `TapeOp` with `tapeSpec` (`rand : 0 → 1`).
Code that calls no oracle is written generically in `ι` and runs unchanged in every oracle world.

`memResize` reads a length from a register; `memResizeI` carries it in the syntax as a word, so both can only set a length below $2^w$, which `memLen` reads back exactly.
Both are the one sizing instruction of the machine, a realloc that zero-fills:

```lean
def zeroResize {α : Type} [Zero α] (a : Array α) (n : ℕ) : Array α :=
  a.take n ++ Array.replicate (n - a.size) 0

def State.resizeBuf (s : State w) (b : BufId) (n : ℕ) : State w :=
  { s with bufs := fun b' => if b' = b then zeroResize (s.bufs b) n else s.bufs b' }
```

Growing keeps the contents and appends zeros, shrinking keeps the prefix that fits, and a resize to 0 frees the buffer; every other buffer and every register are unchanged.
`memLoad`/`memStore` require an index below the length and have no rule otherwise; `memLen` reads the length.
There is no push or pop: code that fills a buffer incrementally keeps its own fill index in a register.
Acquiring a fresh buffer is a resize of an empty one, which yields zeros; the builder's `Mem.alloc`/`Mem.allocI`/`Buf.free` are derived helpers emitting these instructions.
The loop guard is itself a statement, so evaluating it costs instructions.
`c₁ ;; c₂` is notation for `Stmt.seq c₁ c₂`.

## What "Unit Time" Means

Costs come from a `CostModel`: a table indexed by the *instruction*, never by the state.
`Exec S C c s τ s' t d p` charges each instruction its table entry, and every oracle call exactly one unit, so:

- `Exec.straight_time_eq`: a branch-free program's running time is a syntactic constant.
  The proved statement is data-independence of the *abstract time counter*: every input and every sequence of oracle answers yields the same `t`.
  It does not cover memory-access addresses, allocation sizes, memory profiles, or faults; see [Limitations](05-limitations.md).
- One deliberate exception: resizing is charged per word of the *new* length.
  `memResize`(`I`) to length `n` costs `C.memResize + n * C.allocPerWord`, i.e. a base (1 in both shipped tables: the instruction itself, storing the length) plus at least one tick per word of the new length, which covers a realloc copying up to `n` surviving words and zeroing the new ones; so no instruction can acquire `n` words in `o(n)` time.
  The free `memResizeI b 0` costs only the base and credits the whole length.
  The memory profile of a resize is net `newLen - oldLen` and peak `newLen`, since a copying realloc holds old and new at once; `newLen · allocPerWord ≥ newLen` keeps the peak within the time.
  For `memResizeI` the length is an immediate, so static pricing still applies; the dynamic `memResize` reads its length from a register, so its time is data-dependent and it is excluded from `Stmt.Straight`, like a loop.
  The consequence is `Exec.peak_le_time`: in any model with `1 ≤ C.allocPerWord` every execution satisfies `p ≤ t`, so one time certificate bounds both resources.
  The register file has its own static analogue (`Stmt.Straight.regPeak₀_le`, and the combined `Exec.straight_space_le`).
- `Stmt.staticTime?` is the safe way to quote a static time: `some n` iff the code is straight-line with static time `n` (`staticTime?_eq_some`), in which case every execution takes exactly `n` (`Exec.staticTime?_time_eq`); `none` for anything containing `ifNZ`/`whileNZ` or a dynamic `memResize`.
  The raw `staticTime` returns 0 on loops and under-reports the dynamic `memResize`, so it is meaningful only under a `Stmt.Straight` proof, or, for branching but loop-free code, as the upper bound `Exec.time_le_staticTime_of_loopFree`.
- Bounds proved for a generic `C` instantiate to any concrete table: `CostModel.unit` (all 1) or `CostModel.cycles` (a rough modern-CPU latency table).
  The *shape* of the machine guarantees state-independence, the *table* calibrates it.
- Genericity cuts both ways: a degenerate table with a zero entry makes cost claims vacuous, since a model that prices real work at zero certifies any program under any budget.
  `CostModel.Admissible` requires every entry pricing an instruction to be ≥ 1, including the per-op `un`/`bin` entries, the resize base `memResize` and `allocPerWord`; both shipped tables are proved admissible.
  So no instruction is free: under an admissible table every executed instruction, the free included, costs at least a tick.
  Under an admissible model `Exec.peak_le_time` applies through `Exec.peak_le_time_admissible`.

The cost table and its unit-cost instance are defined as follows:

```lean
structure CostModel where
  imm : ℕ := 1
  mov : ℕ := 1
  un : UnOp → ℕ := fun _ => 1
  bin : BinOp → ℕ := fun _ => 1
  memResize : ℕ := 1
  allocPerWord : ℕ := 1
  memLen : ℕ := 1
  memLoad : ℕ := 1
  memStore : ℕ := 1
  branch : ℕ := 1

def CostModel.unit : CostModel := {}
```

The table has no entry for oracle calls: a call costs exactly one time unit whatever the table, the oracle, the arguments or the implementation.
Oracles are computationally magic: what an implementation computes and the state it keeps are not accounted, and what is accounted is the number of calls, at most the running time (`Exec.length_le_time`).

Observe that `memResize` is the resize *base*; `allocPerWord` supplies the size-dependent charge.
Hence the default table charges one step for the resize itself plus one step per word of new length, and one step for releasing a buffer (`memResizeI b 0`).

Consequences for the instruction set:

- Memory is zero-initialised, and the zeroing is paid by the resize's per-word charge; a buffer's contents are exactly its array, and every stored word is a live, charged word.
- No instruction grows a buffer implicitly, so every instruction except a resize is worst-case unit time: no doubling, no amortisation in the machine.
  A growable vector is a library on top (`GrowVec` in the corpus): a fill register plus a doubling `memResize`, amortized by a potential argument.
- `whileNZ` guards are *statements*, not expressions: evaluating a loop condition costs emitted instructions, never free side-computation.
- Words are `BitVec w` (fixed at 64 by the `Caliper64` surface); all arithmetic wraps, mirroring the u64 sort of typical source IRs.

## Execution Judgments

`Exec S C c s τ s' t d p` means that program `c`, starting in state `s`, terminates in `s'` with time $t$, net buffer-memory change $d$, and peak buffer-memory growth $p$, while its oracle calls (oracle, argument words, answer words) are exactly the transcript `τ`.
The judgment is indexed by the interface `S`, not by an implementation: it ranges over every answer of the right length, and an implementation decides which answers are likely ([Oracles](07-oracles.md)).
For a fixed transcript the machine is deterministic (`Exec.deterministic`).
Time is a natural number; the memory indices are integers, since shrinking or freeing a buffer can make the net change negative.

Here are the declaration, its first three rules and the call rule; the remaining constructors are omitted:

```lean
inductive Exec (S : OSpec ι) (C : CostModel) :
    Stmt ι w → State w → Transcript ι w → State w → ℕ → ℤ → ℤ → Prop where
  | skip {s} : Exec S C .skip s [] s 0 0 0
  | seq {c₁ c₂ s s₁ s₂ τ₁ τ₂ t₁ d₁ p₁ t₂ d₂ p₂} :
      Exec S C c₁ s τ₁ s₁ t₁ d₁ p₁ → Exec S C c₂ s₁ τ₂ s₂ t₂ d₂ p₂ →
      Exec S C (c₁ ;; c₂) s (τ₁ ++ τ₂) s₂ (t₁ + t₂) (d₁ + d₂) (max p₁ (d₁ + p₂))
  | imm {d v s} : Exec S C (.imm d v) s [] (s.setReg d v) C.imm 0 0
  | query {o dsts args s ans}
      (ha : args.length = S.dom o) (hd : dsts.length = S.cod o) (hn : dsts.Nodup)
      (hans : ans.length = S.cod o) :
      Exec S C (.query o dsts args) s [⟨o, args.map s.regs, ans⟩] (s.setRegs dsts ans) 1 0 0
  -- Remaining instruction rules omitted.
```

The `seq` rule concatenates transcripts and explains how costs compose: times and net changes add, while the second program's peak is measured relative to the first program's net change. [Memory](02-memory.md) develops the resulting specifications.
