# Concrete Caliper programs, tied to their runtime and memory bounds

Status: prototype on a local branch (`proto/concrete-tree` in `caliper/`, from Caliper `29ca49c`),
not pushed. Reviewed once by Astra; its findings are addressed below. Named programs (imports)
were added after that review and have not been reviewed. Concrete's core is vendored from
zksecurity/concrete@`2873af7` (without the specification module) because the two repositories
use different Lean toolchains; the vendored copy adds named witnesses (below).

## Requirement

Three properties of a Caliper program, each optional:

- **runtime**: a time bound (`TimeTriple`, or `Solves` in the fixed experiment);
- **memory**: a space bound (`SpaceTriple` or `SpaceBound`);
- **concreteness**: the program was written out in the build and can be read back.

When more than one is claimed, they must be about the same program. Programs are built from
other programs, with sharing: a program that uses another must not write, hash or check it again,
or a chain of imports costs quadratic time even with a memoized hash. A large program must be
buildable in steps, without materializing it whole at any point.

## Mechanism

One module in Caliper, `Caliper/ConcreteProgram.lean` (about 350 lines), and about 60 lines in
Concrete:

- **Concrete: named witnesses.** `concrete_witness n` (or `Witness.register`) registers a
  definition `n : Tree` whose value is a witness term: it reads the value once, proves
  `n.concrete : ConcreteTree n D`, and records `D` in an environment extension. A witness term may
  then contain the constant `n`: `concrete_tree` uses `n.concrete` instead of hashing `n` again,
  and `readDag` (so `#check_claim`) reads it as a reference node `Node.ref n` with digest `D`. The
  digest of a tree is unchanged by naming parts of it: a reference has the digest of the tree it
  names, so the commitment is the Merkle digest of the tree written out in full. A constant that
  is not registered is refused.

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
- `concrete_program p` names a program `p : Stmt w`: it defines `p.witness`, the tree of `p`
  written out, proves `p.witness_eq : p.tree = p.witness`, and registers `p.witness`. A claim about
  `p` uses `⟨p.witness, ⟨p, p.witness_eq, …⟩, p.witness.concrete⟩`.
  - *Imports.* Each named program `q` that `p`'s definition mentions as a constant becomes a
    reference to `q.witness`. Write `p = G q`. `G` is evaluated with compiled code on a fresh
    stand-in object for `q`, and the encoder leaves a hole where the stand-in is. The kernel
    checks `(G x).tree = F x.tree` with `x` a variable, where `F` is the tree with the hole, and
    `q.witness_eq` fills the hole. So `q` is not evaluated, encoded, hashed or unfolded by the
    kernel; naming `p` costs only `p`'s own code.
  - *Sharing.* The encoder works on the evaluated `Stmt` value, visits each object once and
    merges equal subtrees, so a program built with sharing is encoded in time linear in its
    distinct objects. The kernel's check of the tree also keeps the sharing (`doubling 20`,
    2²⁰ moves, is checked in well under a second).
  - *Building in steps.* `defineProgram n value` (MetaM) defines `n := value` and names it, so a
    generator commits a program piece by piece: each piece mentions earlier pieces by name, and
    its cost is in its own code. No step reads an earlier piece or holds the whole program: not
    as a `Stmt` value, not as a witness term, not in the kernel. What accumulates is the
    environment's written-out pieces, which concreteness requires anyway.
  - *Limits of imports.* `q` must occur in `p`'s definition as a closed constant. If `G`
    inspects its argument rather than placing it (`match q with …`), the kernel check fails and
    `concrete_program` says so; such a program must be inlined. A named program reached only
    through another definition (a function of `p` that mentions `q` internally) is not detected
    and is written out again, which is correct but costs its size.

Nothing else changes in Caliper or Concrete.

## How the three are tied

- **Same program, by construction.** The runtime and memory bounds are ordinary theorems
  about one constant, `prog`. The claim's proof is
  `⟨prog.witness, ⟨prog, prog.witness_eq, …time…, …space…⟩, prog.witness.concrete⟩`: the
  written-out witness must equal `prog.tree` (checked by the kernel), and `S.Holds prog` is
  built from the same theorems. Two separate existentials, `(∃ c, Time c) ∧ (∃ c, Mem c)`,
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
- **Readback.** `#check_claim` returns the minimal DAG of `W`, with named witnesses as
  references. `Stmt.ofDagNamed?` decodes it, reading and decoding each referenced witness once
  (memoized), and keeps the sharing. That rests on Concrete's reader and its trust conditions
  (`Concrete/Check.lean`; Part II of the extraction note); it is not a Lean theorem. The
  registry of named witnesses is environment state written by `concrete_witness`; like the rest
  of `#check_claim`, it is trusted when the imports are, and a verifier replaying untrusted
  files must rebuild it by registering each witness in order (once each, so linear in total).
  `#check_claim` also requires each reference's theorem `n.concrete : ConcreteTree n D` with the
  recorded `D`, so the digest it uses is the kernel's. `ClaimProgram.extract` proves the remaining step: the tree decodes to a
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
- `thousand`, a straight line of 1,000 instructions, named. `importer` uses `thousand` and the
  sum program twice each; naming it reads neither again, its claim is accepted with a one-node
  witness (a reference), it decodes back to `importer`, and its digest equals the digest of its
  tree written out in full.
- `million` (`doubling 20`, 2²⁰ moves built with sharing, not named in parts): named and claimed;
  its DAG has 24 nodes and decodes to a statement whose two halves are one object at every level.
- Refusals: a program that inspects a named program; an unregistered tree constant used as a
  witness (with a true claim); a readback compared with another program.
- A generator (`generate`) commits 16 chunks and pairs them up by name; the root's claim is
  accepted, decodes to the same program written in one piece, and has the same digest. Outside
  the test suite, 64 and 256 chunks (8 instructions each) both take about 134 ms per chunk, at the
  same peak memory (3.74 and 3.76 GB, the Mathlib import), so the cost is linear and the memory
  does not grow.
- Timing (outside the test suite): naming a 2,000-instruction line takes about 9 s, mostly the
  kernel; a chain of named programs, each adding one instruction to the previous, costs about
  18 ms per step for 100 steps and for 400 steps, so it is linear.

Each test was checked to fail when the expected program is changed. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only.

## Limits and open points

- **`Stmt.tree` itself.** Running `Stmt.tree` (or `witness% p.tree`) on a shared value still
  expands the sharing; `concrete_program` does not run it, and the kernel's check of it keeps
  the sharing.
- **Kernel hashing.** Each new node costs a SHA3 evaluated by the kernel (`decide` per node in
  `concrete_tree`), a few milliseconds each; it dominates every step above. A million
  distinct instructions would take hours. This is Concrete's proof of digests, not this design.
- **Whole-program passes outside building.** `#check_claim`'s axiom collection walks every
  declaration the claim depends on, so checking a claim costs the whole program once (checking
  every intermediate claim would be quadratic). `Stmt.ofDagNamed?` materializes the program,
  shared, for a consumer that wants it.
- **Depth.** `seq` is binary, so `n` straight-line instructions give a tree of depth `n`.
  4,000 worked at default limits; the limit was not searched. Naming parts keeps each tree shallow.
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
