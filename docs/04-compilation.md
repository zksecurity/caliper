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

We inspect each instruction separately, including the per-word charge for allocation:

| Instruction | Real implementation | Cost |
|---|---|---|
| `imm`, `mov` | load-immediate / register move | 1 instr |
| `un`, `bin` | one ALU op (`udiv`/`umod` ≈ 20–40 cycles, a *constant*, tabulated in `CostModel.cycles`) | 1 instr |
| `bin .mulhi` | high word of the widening multiply: `MULHU` (RISC-V M, required by the RVA application profiles), `UMULH` (AArch64), the `RDX` half of `MUL` (x86-64). With `.mul`, the full `2w`-bit product in 2 instructions | 1 instr |
| `shl`, `shr` | shift + compare/mask for the `≥ w ⇒ 0` convention (x86/ARM mask the amount) | 2–3 instr |
| `memLoad`, `memStore` | one load/store at `base + 8·i`; the in-range proof carried by the `Exec` rule means bounds checks can be elided | 1–2 instr |
| `memLen`, `memPop` | load / decrement of the length field | 1 instr |
| `memAlloc`, `memAllocI` | reserve `8n` bytes without initialising: an arena/bump-allocator pointer bump, since buffer names are static and capacities explicit. Charged `memAlloc + n·allocPerWord` with base 0, i.e. at least a tick per word: an over-provision for the O(1) pointer bump that pays the object's whole lifetime and absorbs lazy page-mapping costs, and the price of the `p ≤ t` theorem | O(1) real, O(n) charged |
| `memFree` | release to the arena: no per-element work for a `u64` buffer, and its O(1) cost was priced into the per-word acquisition charge. A `mem.free` with no matching acquisition is statically detectable and elidable, like `free(NULL)` | O(1) real, 0 charged |
| `memPush` | store at `base + 8·len` plus length increment, capacity proved sufficient: worst-case O(1), no doubling | 1–2 instr |
| `ifNZ`, `whileNZ` guard | test + branch | 2 instr |
| `query` | no lowering of its own: depends on the oracle, see [Oracle Calls](#oracle-calls) | 1 charged |

The peak-memory bound transfers one summand at a time.
Buffers: physical footprint = sum of reserved capacities = exactly what the dynamic profile charges, up to allocator metadata and fragmentation (a small constant for the few, long-lived, word-aligned buffers this machine uses); no shrinking policy or amortization argument is needed, since capacity changes only at `memAlloc`/`memFree`.
Registers: the file's physical demand is a frame of `regPeak₀` word slots, by interval-coloring the statically inferred live ranges.
On the model side the buffer identification is backed by the `State.WellFormed`/`State.liveMem` theorems: over every state reachable from an honest start, `d` is the exact change and `p` a true high-water mark of the absolute footprint, so "sum of reserved capacities" is a well-defined quantity the profile really tracks.

Supporting facts, all discharged by the machine's design rather than by proof:

- The syntax of any program mentions finitely many registers and buffer names, both known statically.
  Registers become stack slots (L1-resident) or machine registers; each buffer becomes its own `Vec<u64>`.
  No dynamic name ever needs resolving, and the certified peak live count (`Stmt.regPeak₀`), not the number of fresh names, is the physical register demand.
- Words are exactly `u64`; no bignum arithmetic can hide inside an instruction (this is why the DSL exists instead of measuring Lean's GMP-backed `Nat`).
- No instruction other than `query` does hidden work the model fails to charge: `memAlloc` reserves without initialising precisely so that no hidden `memset` exists, freeing a `u64` buffer has no per-element work, and allocation's per-word charge over-states the allocator's O(1) reservation.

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

The formal definitions are in [Machine Model](01-machine-model.md#execution-judgments) and [Memory](02-memory.md).
The distinction between the machine-checked bounds and this implementation argument is stated in [Limitations](05-limitations.md).
