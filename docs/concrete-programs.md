# Concrete Caliper programs, tied to their runtime and memory bounds

Status: prototype on a local branch (`proto/concrete-tree` in `caliper/`, from Caliper `29ca49c`),
not pushed. Concrete's core is vendored from zksecurity/concrete@`2873af7` (without the
specification module) because the two repositories use different Lean toolchains.

## Requirement

Three properties of a Caliper program, each optional:

- **runtime**: a time bound (`TimeTriple`, or `Solves` in the fixed experiment);
- **memory**: a space bound (`SpaceTriple` or `SpaceBound`);
- **concreteness**: the program was written out in the build and can be read back.

When more than one is claimed, they must be about the same program.

## Mechanism

One small module, `Caliper/ConcreteProgram.lean` (about 130 lines):

- `Stmt.tree : Stmt w → Concrete.Tree`. A statement is `node (tag :: operands)`. Numbers
  (registers, buffers, immediates, word values, operator indices) are leaves holding their
  shortest little-endian bytes (`Tree.ofNat`). Sub-statements are children.
- `Stmt.ofTree? w : Tree → Option (Stmt w)` reads a tree back, and
  `Stmt.ofTree?_tree : Stmt.ofTree? w c.tree = some c`. So the encoding is injective
  (`Stmt.tree_injective`) and decoding the extracted tree gives the program.
- `ClaimProgram R D := ClaimTree (fun t => ∃ c, c.tree = t ∧ R c) D`. This is an ordinary
  Concrete claim, so Concrete's `#check_claim` checks it unchanged and reads the tree back
  from the proof.

Nothing else changes in Caliper or Concrete.

## How the three are tied

- **Same program, by construction.** The runtime and memory bounds are ordinary theorems
  about one constant, `prog`. The concrete claim's proof is
  `⟨witness% prog.tree, ⟨prog, rfl, ⟨time, space⟩⟩, by concrete_tree⟩`: the written-out
  witness `W` must equal `prog.tree` (checked by the kernel), and `R prog` is built from
  the same theorems. The bounds and the committed tree sit under one binder, so they cannot
  be about different programs. Two separate existentials, `(∃ c, Time c) ∧ (∃ c, Mem c)`,
  would not be tied, and a shared digest ties only up to a SHA3 collision.
- **Same run.** Caliper's machine is deterministic for a fixed tape (`Exec.deterministic`),
  so a time bound and a space bound for the same program and precondition describe the same
  execution, and `TimeTriple.and_space` recombines them into one `Triple`.
- **Readback.** `#check_claim` returns the minimal DAG of `W` (Part II of the extraction
  note), and `ClaimProgram.extract` says this tree decodes to a program with property `R`.
  The example's test decodes the extracted tree and compares it with `prog`.

## Optionality

- No concreteness: state the bounds as theorems about `prog`, or as `∃ c, R c`. No Concrete
  machinery is involved, and the program may come from an existence argument.
- Concreteness with any subset of the bounds: choose `R`. With `R := fun _ => True` the claim
  only says that the program was written out. The concrete claim implies `∃ c, R c`.

## Worked example

`Examples/ConcreteSum.lean`: `SumBuf.code 0` (sum a buffer). Its time bound (`6n + 5`) and its
memory bound (no allocation) are separate theorems, `R` is their conjunction for every input
buffer, `#check_claim` accepts the claim, and the extracted tree decodes to the program. A
consumer recovers one `Triple` for the committed program. Everything builds with only
`propext`, `Classical.choice` and `Quot.sound`.

## Open points

- **Who chooses `R`.** `R` is part of the verifier's claim. The verifier has to read it, as
  with any Concrete claim: it fixes the problem, the input condition, the cost model, the
  tape and the bounds. A fixed menu of claim forms (time, memory, both, over Caliper's fixed
  experiment) would make that review smaller.
- **Depth.** `seq` is binary, so a straight-line program of `n` instructions gives a tree of
  depth `n`. Concrete's reader and Lean's kernel recurse once per level. Flattening the right
  spine of `seq` into one node would give depth proportional to nesting, at the cost of a
  slightly larger decoder.
- **Word width.** The tree does not record `w`. The claim's type fixes it, and decoding takes
  it as a parameter.
- **Toolchains.** A real integration needs Caliper to depend on Concrete with one toolchain;
  here Concrete's core is copied in.
