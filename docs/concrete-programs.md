# Concrete Caliper programs, tied to their runtime and memory bounds

Status: prototype on a local branch (`proto/concrete-tree` in `caliper/`, from Caliper `29ca49c`),
not pushed. Reviewed once by Astra; its findings are addressed below. Concrete's core is vendored from zksecurity/concrete@`2873af7` (without the
specification module) because the two repositories use different Lean toolchains.

## Requirement

Three properties of a Caliper program, each optional:

- **runtime**: a time bound (`TimeTriple`, or `Solves` in the fixed experiment);
- **memory**: a space bound (`SpaceTriple` or `SpaceBound`);
- **concreteness**: the program was written out in the build and can be read back.

When more than one is claimed, they must be about the same program.

## Mechanism

One small module, `Caliper/ConcreteProgram.lean` (about 200 lines):

- `Stmt.tree : Stmt w → Concrete.Tree`. A statement is `node (tag :: operands)`. Numbers
  (registers, buffers, immediates, word values, operator indices) are leaves holding their
  shortest little-endian bytes (`Tree.ofNat`). Sub-statements are children.
- `Stmt.ofTree? w` reads a tree back, and `Stmt.ofTree?_tree : Stmt.ofTree? w c.tree = some c`,
  so the encoding is injective (`Stmt.tree_injective`). `Stmt.ofDag? w` decodes the DAG that
  `#check_claim` returns bottom-up, once per distinct node, keeping the sharing. Both use one
  per-node decoder, `decodeNode`.
- `Spec w`: the verifier's statement of what a program must do and cost. It fixes one cost
  model, tape, input type, precondition and postcondition, and selects a time bound, a memory
  bound, or both. `Spec.Holds S c` says `c` meets every selected bound.
- `ClaimSpec S D := ClaimProgram S.Holds D`, where
  `ClaimProgram R D := ClaimTree (fun t => ∃ c, c.tree = t ∧ R c) D`. This is an ordinary
  Concrete claim, so Concrete's `#check_claim` checks it unchanged and reads the tree back.
- `tree_rfl` proves `prog.tree = W` by handing `Eq.refl` to the kernel. The elaborator's `rfl`
  gives up at about a thousand instructions; the kernel does not.

Nothing else changes in Caliper or Concrete.

## How the three are tied

- **Same program, by construction.** The runtime and memory bounds are ordinary theorems
  about one constant, `prog`. The claim's proof is
  `⟨witness% prog.tree, ⟨prog, by tree_rfl, …time…, …space…⟩, by concrete_tree⟩`: the
  written-out witness `W` must equal `prog.tree` (checked by the kernel), and `S.Holds prog`
  is built from the same theorems. Two separate existentials, `(∃ c, Time c) ∧ (∃ c, Mem c)`,
  would not be tied, and a shared digest ties only up to a SHA3 collision.
- **Same executions.** `Spec` fixes the cost model, tape, input, precondition and
  postcondition once for both bounds. Caliper's machine is deterministic for a fixed tape, so
  the two bounds describe one execution from each admissible state, and `Spec.Holds.triple`
  recombines them into one `Triple` (via `TimeTriple.and_space`).
- **Why `Spec` and not an arbitrary `R`.** Astra's review compiled two accepted claims of
  `ClaimProgram R` that defeat the intent while being true as written: `R c := zeroTime skip ∧
  zeroSpace c` (the time bound is about another program), and a time bound on the all-zero
  tape with a space bound on the all-one tape whose postconditions contradict each other.
  `ClaimProgram` with a free `R` guarantees exactly `R`; the verifier-owned `Spec` is what
  makes the bounds share the program and the execution. The verifier must still name the
  expected claim itself, as with any Concrete claim.
- **Readback.** `#check_claim` returns the minimal DAG of `W`. That rests on Concrete's reader
  and its trust conditions (`Concrete/Check.lean`; Part II of the extraction note); it is not
  a Lean theorem. `ClaimProgram.extract` proves the remaining step: the tree decodes to a
  program satisfying the claim. The claim as a proposition does not force a written-out
  witness (for any `c`, `ClaimProgram (fun _ => True) c.tree.digest` holds by reflexivity);
  only acceptance by `#check_claim` does, so a consumer that needs the program must require it.

## Optionality

- No concreteness: state the bounds as theorems about `prog`, or as `∃ c, S.Holds c`. No
  Concrete machinery is involved, and the program may come from an existence argument.
- Concreteness with any subset of the bounds: set `time` and `space` in `Spec`. With neither,
  `ClaimSpec S` says only that the program was written out and meets nothing else; with
  `ClaimProgram (fun _ => True)` the same without a `Spec`.

## Worked example and tests

`Examples/ConcreteSum.lean`:

- `SumBuf.code 0` (sum a buffer). Its time bound (`6n + 5`) and memory bound (no buffer growth)
  are separate theorems. `sumSpec` selects both, `#check_claim` accepts the claim, the
  extracted DAG decodes to the program, and a consumer recovers one `Triple`.
- A straight line of 1,000 instructions, claimed and checked. Timing of the whole file
  (elaboration, kernel and check): 15 s for 1,000 instructions and 52 s for 4,000.
- `doubling 16` (`p ;; p`, 16 times): the DAG has 20 nodes and decodes to a statement whose two
  halves are one object at every level.

Each test was checked to fail when the expected program is changed. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only.

## Limits and open points

- **Encoding a shared program.** `Stmt.tree` is a plain recursion, so it expands sharing in
  the `Stmt` value: `doubling n` takes time `2 ^ n` to encode, although its DAG is small. Programs
  built with heavy sharing need a memoized encoder.
- **Depth.** `seq` is binary, so `n` straight-line instructions give a tree of depth `n`.
  4,000 worked at default limits; the limit was not searched.
- **Decoder.** `Stmt.ofTree?` is a left inverse, not a validator: it accepts `[0]` as well as
  `[]` for zero and reduces an immediate modulo `2 ^ w`. A claim's tree is always the canonical
  encoding (the claim says `c.tree = t`); a tree from elsewhere should be re-encoded and
  compared.
- **Word width.** The tree does not record `w` (`imm 0 255` has the same tree at widths 8 and
  64). The claim's type fixes it. A standalone artifact should carry it.
- **Memory metric.** The memory bound is `SpaceTriple`'s: net and peak buffer growth relative
  to the initial state. It does not count registers, and freeing then reallocating the same
  amount stays within a zero bound. Caliper's `SpaceBound` (with registers) or `AllocFree` are
  the alternatives if those matter; `Spec` would need a field for them.
- **Toolchains.** A real integration needs Caliper to depend on Concrete with one toolchain;
  here Concrete's core is copied in.
