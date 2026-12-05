# The Compilation Contract

[Documentation](00-overview.md)

The intended contract is concrete: every `Stmt` instruction other than the oracle call `query` is implementable in a constant number of machine instructions on a 64-bit CPU.
The goal is that an `Exec` derivation of cost `t` in the unit model corresponds to a real execution of at most `c · t` cycles,
with `c` the maximum overhead across the instruction set.
This is an implementation argument; there is no verified backend establishing it.
Oracle calls are outside the table and treated in [Oracle Calls](#oracle-calls) below.

That claim is relative to the built word width `w`: one `w`-word operation is a constant number of machine operations *for the `w` the code was built at*.
The core is generic in `w`, and nothing stops instantiating it at a million-bit word, but that is a different machine, whose "unit" add is a million-bit add and whose `c` is correspondingly enormous.
The claims in this chapter are therefore about the fixed 64-bit surface `Caliper64`: words are exactly `u64`, downstream users pin `w = 64`, and the table below is a table about 64-bit hardware.

We inspect each instruction separately, including the per-word charge for resizing:

| Instruction | Real implementation | Cost |
|---|---|---|
| `imm`, `mov` | load-immediate / register move | 1 instr |
| `un`, `bin` | one ALU op (`udiv`/`umod` ≈ 20–40 cycles, a *constant*, tabulated in `CostModel.cycles`) | 1 instr |
| `bin .mulhi` | high word of the widening multiply: `MULHU` (RISC-V M, required by the RVA application profiles), `UMULH` (AArch64), the `RDX` half of `MUL` (x86-64). With `.mul`, the full `2w`-bit product in 2 instructions | 1 instr |
| `shl`, `shr` | shift + compare/mask for the `≥ w ⇒ 0` convention (x86/ARM mask the amount) | 2–3 instr |
| `memLoad`, `memStore` | one load/store at `base + 8·i`; the in-range proof carried by the `Exec` rule means bounds checks can be elided | 1–2 instr |
| `memLen` | load of the length field | 1 instr |
| `memResize`, `memResizeI` to `n > 0` | `realloc` to `8n` bytes with zero fill: keep the first `min(len, n)` words, zero words `len .. n` when growing (in place when the arena region has room, otherwise allocate, copy the at most `n` surviving words, release the old region), set the length to `n`. Charged `memResize + n·allocPerWord` with base 1, i.e. a tick for the instruction and at least a tick per word of the new length: this covers the copy and the zeroing, pays the object's whole lifetime, absorbs lazy page-mapping costs, and is the price of the `p ≤ t` theorem | O(n) worst case real, O(n) charged |
| `memResizeI b 0` (free) | release to the arena: set the length to 0, no per-element work for a `u64` buffer, and its O(1) cost was priced into the per-word charges of the resizes that acquired the words. A free of a never-acquired buffer is statically detectable and elidable, like `free(NULL)` | O(1) real, base (1) charged |
| `ifNZ`, `whileNZ` guard | test + branch | 2 instr |
| `query` | no lowering of its own: depends on the oracle, see [Oracle Calls](#oracle-calls) | 1 charged |

The peak-memory bound transfers one summand at a time.
Buffers: the live footprint = sum of buffer lengths = exactly what the dynamic profile charges, and that is the only buffer bound proved.
What an allocator needs on top of the live words is its own business ([Limitations](05-limitations.md)): a reclaiming allocator needs the live words plus metadata and fragmentation; a non-reclaiming bump arena needs the cumulative allocation, which during a run is at most the running time when `1 ≤ allocPerWord`, not a multiple of the peak; fixed per-buffer regions need the sum of their capacities.
No shrinking policy or amortization argument is needed inside the backend, since lengths change only at explicit `memResize`/`memResizeI` instructions (amortized growth, as in the corpus `GrowVec`, is a library-level argument over those explicit resizes).
Registers: for straight-line code the file's physical demand is a frame of `regPeak outs` word slots, `outs` the registers holding results at exit, by interval-coloring the statically inferred live ranges.
For branching code `regPeak` bounds the registers live at any one point, which is not a frame size: live ranges that cross an `ifNZ` join are not intervals, and coloring them can need more slots.
On the model side the buffer identification is backed by the `State.liveMem` theorems: `d` is the exact change and `p` a true high-water mark of the absolute footprint.

Supporting facts, all discharged by the machine's design rather than by proof:

- The syntax of any program mentions finitely many registers and buffer names, both known statically.
  Registers become stack slots (L1-resident) or machine registers; each buffer becomes its own `Vec<u64>`.
  No dynamic name ever needs resolving, and the register demand is set by the live ranges (`Stmt.regPeak` with the results live at exit, exact for straight-line code), not by the number of fresh names.
- Words are exactly `u64`; no bignum arithmetic can hide inside an instruction (this is why the DSL exists instead of measuring Lean's GMP-backed `Nat`).
- No instruction other than `query` does hidden work the model fails to charge: the per-word charge on a resize's new length covers both the zero fill of the new words and a realloc's copy of the surviving prefix, and freeing a `u64` buffer has no per-element work.

## Oracle Calls

A call costs exactly one time unit whatever the cost table, the port, the words it moves or the implementation, and it is memory-neutral.
Oracles are computationally magic: whatever an implementation computes, and whatever state it keeps, is outside the abstract cost.
The unit price is therefore not a claim about real work, and the `c · t` contract above says nothing about calls.
How a call lowers depends on the oracle behind its port:

- A *concrete* oracle, such as a real hash (`realHash H`) or a seeded sampler, is a routine on the real machine.
  If its routine takes at most `K` machine instructions, a run of time `t` takes at most `(c + K) · t` instructions, since a run makes at most `t` calls (`Exec.length_le_time`).
  That is the same kind of implementation argument as the table, and `K` is the oracle's, not the machine's.
- The way to charge a concrete oracle *inside* the model is linking: write the oracle as Caliper code, a handler, and substitute it for the port (`Stmt.subst`, `Stmt.link`; see [Oracles](07-oracles.md#linking-caliper-code-for-an-oracle)).
  The linked program no longer calls that port, its handler code is counted like any code, and `ProbTriple.subst` transfers the specification with expected time `K · T` for a handler of worst-case time `K`.
  The contract then applies to the linked program as to any other code.
- An *ideal* oracle, such as the uniform tape `uniformImpl`, the lazily sampled random oracle `lazyRO`, a fresh-answer port or an adversary's oracle, is a mathematical object and has no lowering at all.
  A statement proved against it is a statement about the ideal world.
  Realizing a uniform tape by an entropy source or a pseudorandom generator is outside the model, and so is the claim that the realization is close to the ideal law.

No shipped backend consumes oracle calls.
The RV64 test lowering ([CaliperTest/RV64.lean](../CaliperTest/RV64.lean)) rejects every `query`, tape draws included and also inside blocks, with the explicit error `queryUnsupported`; it is generic in the port type, so query-free code lowers at whatever port type it is used at.
The differential suite therefore covers deterministic code only.

## Memory Hierarchy

One further qualification: `c` is uniform over the memory hierarchy, so a `memLoad` costs the same whether it hits L1 or DRAM.
The *count* of memory accesses is exact; sensitivity to their unit price is a `CostModel` calibration question, not a soundness one.

## The Realloc Contract

A backend realizes `memResize b n`/`memResizeI b n` as a zero-filling `realloc` of buffer `b` to `n` words with the exact semantics of `State.resizeBuf`: the first `min(len, n)` words survive unchanged, any further words up to `n` read 0, the length becomes `n`, and no other buffer is affected.
In Rust this is `Vec::resize(n, 0)` (optionally followed by `shrink_to_fit`); in C, `realloc` plus a `memset` of the new tail, with the length kept in the buffer descriptor.
The work may be proportional to `n` (a copy of the surviving words and the zeroing of the new ones), which the `n · allocPerWord` charge pays for; `n = 0` releases the buffer.
The transient space of a copying realloc, old and new region live together, is inside the certified profile: a resize's peak is the whole new length `n` above the footprint before it, so a backend may always copy.
The RV64 test lowering (`CaliperTest/RV64.lean`) realizes it in place over preassigned per-buffer regions: a loop zeroes words `len .. n`, then `len ← n`; it is checked against the reference interpreter by the differential vectors, including a doubling vector (`grow_vec`) and a shrink-then-regrow one (`resize_shrink`) whose regrown words must read 0 although the arena still holds their old values.

The formal definitions are in [Machine Model](01-machine-model.md#execution-judgments) and [Memory](02-memory.md).
The distinction between the machine-checked bounds and this implementation argument is stated in [Limitations](05-limitations.md).
