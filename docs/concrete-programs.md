# Specifications and concrete runtime claims

Status: `Caliper.Spec` is part of the core library. `ConcreteRuntime` is in the opt-in library
`CaliperConcrete`, which is not a default target and which nothing in `Caliper`,
`CaliperExamples` or `CaliperTest` imports; CI builds it (`lake build --wfail
CaliperConcrete`). The first design, for the pre-oracle machine (`Stmt w`, fixed tape), was
reviewed once by Astra and its findings are addressed below; named programs and the oracle port
encoding were added after that review and have not been reviewed. Concrete is a Lake dependency
(zksecurity/concrete, pinned by commit in `lakefile.lean`, on Caliper's Lean and Mathlib).

## Requirement

Three properties of a Caliper program, each optional:

- **runtime**: an expected-time bound;
- **memory**: a bound on buffer growth (net and peak);
- **concreteness**: the program was computed in the build (and, for a claim that names only its
  digest, written out in the proof and read back).

A runtime or memory specification must be expressible without Concrete. When more than one
property is claimed, they must be about the same program and the same executions. Programs are
built from other programs, with sharing: a program that uses another must not write, hash or
check it again, or a chain of imports costs quadratic time even with a memoized hash. A large
program must be buildable in steps, without materializing it whole at any point.

## The specification, in core: `Caliper/Spec.lean`

```lean
structure Spec (ι : Type) (w : ℕ) where
  S : OSpec ι
  C : CostModel
  σ : Type
  I : Impl ι σ w
  Input : Type
  Pre : Input → State w → σ → Prop
  Post : Input → State w → σ → Prop
  time : Option (Input → ℝ≥0∞) := none     -- expected time bound, if claimed
  space : Option (Input → ℤ × ℤ) := none    -- net and peak buffer growth, if claimed
```

A `Spec` fixes, once for every selected bound, the oracle interface, the implementation of the
oracles (a uniform tape, a lazy random oracle, a fixed tape, `Impl.empty` for query-free code),
the cost model, the input type, and a pre- and postcondition that may read the hidden oracle
state. The two bounds are the two halves of `ProbTriple`:

- `ProbTimeTriple S I C P c Q T`: mass one on `Q` and expected running time at most `T`;
- `ProbSpaceTriple S I C P c Q D M`: mass one on `Q ∧ d ≤ D ∧ p ≤ M`.

`Spec.Holds Sp c` says that `c` meets every selected bound for every input.
`Spec.Holds.probTriple` recombines them, when both are selected, into one
`ProbTriple Sp.S Sp.I Sp.C (Sp.Pre i) c (Sp.Post i) (T i) (B i).1 (B i).2`: two almost-sure
events intersect almost surely (`wp_ind_and_eq_one`, from monotonicity, additivity and the Kraft
bound of `wp`). `ProbTimeTriple.and_space` is the same step for any two halves with one
precondition.

Deterministic reasoning enters through bridges: a query-free `TimeTriple` or `SpaceTriple` is a
time or memory half under every implementation, with any hidden-state invariant framed
(`ProbTimeTriple.of_timeTriple`, `ProbSpaceTriple.of_spaceTriple`, by the point evaluation
`wp_of_exec_nil` that `ProbTriple.of_triple` uses). So a deterministic program's separately proved
time and space theorems give `Spec.Holds`. `ProbTriple.time` and `ProbTriple.space` split a
probabilistic triple, and `Spec.Holds.of_probTriple` builds `Spec.Holds` from one.

This replaces the first design's fixed-tape `Spec` (cost model, tape, deterministic
`TimeTriple`/`SpaceTriple`): a fixed tape is now one implementation among others.

## Concrete runtime claims: `CaliperConcrete`

The library depends on `Caliper` and on Concrete. From Concrete it uses:

- **Concrete trees.** `ConcreteTree t D := t.digest? = some D ∧ Typical D`, where
  `Typical D := 2 ^ 128 ≤ D` is the gate that makes a proof evaluate SHA3 on the tree (see
  Concrete's README). Digests are SHA3-256 read big-endian, written as hex numerals.
- **Named witnesses.** A witness term may contain a constant `n`, a `Tree` definition whose
  value is itself a witness term, in place of the subtree it names. `concrete_witness n` (or
  `Witness.register`) reads the value once and proves `n.digest : n.digest? = some D`, which
  `concrete_tree` then uses instead of hashing `n` again. `#check_claim` reads every named
  witness a claim refers to from its definition, once each, refuses one that is not written out,
  and returns one self-contained DAG. There is no registry: the only state is the declarations,
  which the kernel checks. The digest of a tree is unchanged by naming parts of it, so the
  commitment is the Merkle digest of the tree written out in full.

- **The encoding** (`CaliperConcrete/Program.lean`). `Stmt.tree : Stmt ι w → Concrete.Tree`,
  for `[Encodable ι]`. A statement is `node (tag :: operands)`. Numbers (registers, buffers,
  immediates, word values, operator indices) are leaves holding their shortest big-endian
  bytes (`num`); sub-statements are children. A port is the number `Encodable.encode o`,
  and a call `.query o dsts args` is the flat node `[3, encode o, |dsts|, dsts…, args…]`, the
  length of `dsts` fixing the split. A tape draw is a call to the tape port and has no tag of its
  own. `TapeOp` has code `0`; `Sum` and `Empty` use Mathlib's instances (`inl a` at `2a`, `inr b`
  at `2b + 1`); an example port type gets a hand-written instance next to its claim (`ROIdx`:
  `hash` `0`, `program` `1`). Under the first design numbers were little-endian, so a
  program with a number of two or more bytes (`.mov 256 0`) or a call has a new tree.
- `Stmt.ofTree? ι w` reads a tree back, and `Stmt.ofTree?_tree : Stmt.ofTree? ι w c.tree = some c`
  (ports through `Encodable.encodek`), so the encoding is injective (`Stmt.tree_injective`).
  `Stmt.ofDag? ι w` decodes the DAG that `#check_claim` returns bottom-up, once per distinct
  node, keeping the sharing. Both use one per-node decoder, `decodeNode`.
- `ConcreteProgram R D := ∃ t, (∃ c, c.tree = t ∧ R c) ∧ ConcreteTree t D`: some program with
  property `R` has a concrete tree with digest `D`. This is Concrete's claim shape, so Concrete's
  `#check_claim` checks it unchanged and reads the tree back. `ConcreteProgram.extract` proves
  that the tree decodes to a program with property `R`.
- **`ConcreteRuntime Sp c D := Runtime Sp c ∧ ConcreteTree c.tree D`**: the program `c` meets
  the verifier-owned `Sp` (`Runtime Sp c := Sp.Holds c`, in `Caliper.Spec`), and its tree has
  digest `D`. One `c` is in both conjuncts, so the bounds and the digest are about one program.
  With `D` a numeral, `Typical D` makes the second conjunct provable only by computing SHA3 of
  a tree: of `c.tree`, or of another program's tree, which equals it unless SHA3 has a
  collision. So a program with digest `D` was computed in the build whatever term names `c`,
  and `c` need not be written out in the proof. `#check_runtime thm : claim` checks the rest:
  `thm` proves `claim D` for the verifier's `claim`, `D` is a numeral, `claim D` unfolds to
  `ConcreteRuntime Sp c D`, and only the standard axioms are used. `ConcreteRuntime.runtime`
  forgets the digest, `ConcreteRuntime.program` gives `ConcreteProgram Sp.Holds D`, and
  `Spec.Holds.probTriple` one `ProbTriple`.
- **Named programs** (`CaliperConcrete/Named.lean`). `concrete_program p` names a program
  `p : Stmt ι w`: it defines `p.witness`, the tree of `p` written out, proves
  `p.witness_eq : p.tree = p.witness`, and registers `p.witness`. A claim about `p` uses
  `⟨p.witness, ⟨p, p.witness_eq, …⟩, by concrete_tree⟩`.
  - *Imports.* Each named program `q` of `p`'s own type that `p`'s definition mentions as a
    constant becomes a reference to `q.witness`. Write `p = G q`. `G` is evaluated with compiled
    code on a fresh stand-in object for `q`, and the encoder leaves a hole where the stand-in is.
    The kernel checks `(G x).tree = F x.tree` with `x` a variable, where `F` is the tree with the
    hole, and `q.witness_eq` fills the hole. So `q` is not evaluated, encoded, hashed or unfolded
    by the kernel; naming `p` costs only `p`'s own code. If the kernel refuses, the environment
    is restored: no witness and no `witness_eq` is left behind.
  - *The evaluator and ports.* `G` is evaluated at its own port type: the program value is not
    renamed (a renaming `c.mapO encode` would rebuild it, losing its sharing). The encoder reads
    it through the runtime type `Stmt ℕ 0`, which has the representation of every `Stmt ι w`
    (constructors do not depend on `ι` or `w`, a word is a number at runtime, a port is a boxed
    field of the type parameter), and never inspects a port: it passes it to the compiled
    `Encodable.encode` of `ι`, evaluated alongside `G`. Holes are fresh objects recognised by
    address, so no register, buffer or port code is reserved for them. Whatever the encoder
    produces, the kernel checks against `Stmt.tree`. The evaluator is `unsafe` code behind
    `implemented_by`, like Concrete's `Witness.addr`: metaprogram code, used by no proof.
  - *Sharing.* The encoder works on the evaluated `Stmt` value, visits each object once and
    merges equal subtrees, so a program built with sharing is encoded in time linear in its
    distinct objects. The kernel's check of the tree also keeps the sharing (`doubling 20`,
    2²⁰ moves, is checked in well under a second).
  - *Building in steps.* `defineProgram n value` (MetaM) defines `n := value` and names it, so a
    generator commits a program piece by piece: each piece mentions earlier pieces by name, and
    its cost is in its own code. No step reads an earlier piece or holds the whole program: not
    as a `Stmt` value, not as a witness term, not in the kernel. What accumulates is the
    environment's written-out pieces, which concreteness requires anyway.
  - *Limits of imports.* `q` must occur in `p`'s definition as a closed constant of `p`'s type.
    If `G` inspects its argument rather than placing it (`match q with …`, `q.mapO e`), the
    kernel check fails and `concrete_program` says so; such a program must be inlined. A named
    program of another port type or width (the tape subroutine renamed into a game world with
    `mapO`) is not a hole: it is evaluated and written out in place, which is correct but costs
    its size. A named program reached only through another definition (a function of `p` that
    mentions `q` internally) is not detected and is written out again.

## How the properties are tied

- **Same program, by construction.** The bounds are ordinary theorems about one constant,
  `prog`. The claim's proof is `⟨prog.witness, ⟨prog, prog.witness_eq, holds⟩,
  by concrete_tree⟩`: the written-out witness must equal `prog.tree` (checked by the
  kernel), and `Sp.Holds prog` is built from those theorems. Two separate existentials,
  `(∃ c, Time c) ∧ (∃ c, Mem c)`, would not be tied, and a shared digest ties only up to a SHA3
  collision.
- **Same executions.** `Spec` fixes the interface, implementation, cost model, input,
  precondition and postcondition once for both bounds, so both are statements about the one
  execution law of `c` from each admissible machine and oracle state, and
  `Spec.Holds.probTriple` recombines them into one `ProbTriple`.
- **Why `Spec` and not an arbitrary `R`.** Astra's review compiled two accepted claims of
  `ConcreteProgram R` (then `ClaimProgram R`) that defeat the intent while being true as
  written: `R c := zeroTime skip ∧ zeroSpace c` (the time bound is about another program), and a
  time bound on the all-zero tape with a space bound on the all-one tape whose postconditions
  contradict each other. `ConcreteProgram` with a free `R` guarantees exactly `R`; the
  verifier-owned `Spec` is what makes the bounds share the program and the execution law. With
  oracles the second finding becomes two different implementations, which `Spec`'s single `I`
  rules out. The verifier must still name the expected claim itself, as with any Concrete claim.
- **Readback.** Readback is the argument that the committed tree is the program: every tree a
  claim accepts decodes back to a program with the claimed property. `Stmt.ofTree?` on the
  expanded tree is the proved decoder (`Stmt.ofTree?_tree`, `ConcreteProgram.extract`).
  `#check_claim` returns the minimal DAG of the witness, named witnesses read in place, and
  `Stmt.ofDag?` decodes that DAG with the same per-node decoder, keeping the sharing, so a
  consumer gets the program without expanding it; its traversal is not itself proved. Every
  accepted tree decodes, including one that names a number (a tag or a register) rather than a
  program; the examples check both cases. Both rest on Concrete's reader and its trust
  conditions (Concrete's `Concrete/Check.lean`; Part II of the extraction note).
  `#check_claim` reads each referenced witness's definition, a declaration the kernel has
  checked (after a replay, for untrusted files), and no other environment state, so a verifier
  has nothing to rebuild; checking a claim reads each named witness once (linear in the program
  written out). `ConcreteProgram.extract` proves the
  remaining step: the tree decodes to a program satisfying the claim. The claim as a
  proposition forces SHA3 to be evaluated on the tree (through `Typical`, under Concrete's
  assumption), but not that the tree is written out in the proof; only acceptance by
  `#check_claim` does, so a consumer that needs the program must require it.

## Optionality

- No concreteness: state the bounds as a `Spec` and prove `Sp.Holds prog`, or `∃ c, Sp.Holds c`.
  This is core Caliper (`import Caliper.Spec`); no Concrete module is built
  (`lake build Caliper` builds none), and the program may come from an existence argument.
- Concreteness with any subset of the bounds: depend on `CaliperConcrete` and set `time` and
  `space` in `Spec`. With neither, `ConcreteRuntime Sp c` says only that `c` was computed and
  meets nothing else; `ConcreteProgram (fun _ => True)` says that some program was written out,
  without naming it.

## Worked examples and tests

`CaliperConcrete/Examples.lean` (namespace `CaliperConcrete.Sum`):

- `SumBuf.code 0` over no oracle (`Stmt Empty 64`). Its time bound (`6n + 5`) and memory bound
  (no buffer growth) are separate deterministic theorems. `sumSpec` (interface `OSpec.empty`,
  implementation `Impl.empty`) selects both, `holds` builds `Spec.Holds` through the two bridges,
  `#check_runtime` accepts the `ConcreteRuntime` claim and refuses it against another program's
  claim or with a digest that is not a numeral, and a consumer recovers one `ProbTriple`.
- `thousand`, a straight line of 1,000 instructions, named. `importer` uses `thousand` and the
  sum program twice each; its witness refers to both by name, its claim is accepted, the
  DAG reads both through their names, it decodes back to `importer`, and its digest equals the digest
  of its tree written out in full.
- `million` (`doubling 20`, 2²⁰ moves built with sharing, not named in parts): named and
  claimed; its witness's DAG has 24 nodes and decodes to a statement whose two halves are one
  object at every level.
- Refusals: a program that inspects a named program (and leaves nothing behind); a tree
  constant whose value is not written out (`Classical.choose`) used as a witness, with a true
  claim.
- A generator (`generate`) commits 16 chunks and pairs them up by name; the root's claim is
  accepted, decodes to the same program written in one piece, and has the same digest.

`CaliperConcrete/Oracle.lean` (namespace `CaliperConcrete.Oracle`):

- The random-oracle game of `CaliperExamples/ROReuse.lean` (two uniform draws, the library swap,
  one hash) at width 64, over `TapeOp ⊕ ROIdx`. `gameRuntime` fixes the implementation
  `uniformImpl.sum (lazyRO 1)`, the unit cost model, and for each initial table `T₀` the
  precondition and postcondition of `game_spec`, which read the RO table; it selects the expected
  time `gameTime .unit` and no buffer growth. `game_spec` gives `Spec.Holds`
  (`Spec.Holds.of_probTriple`); `#check_runtime` accepts the claim, and the same code with its
  ports swapped has another digest.
- `twoGames`: the named game twice around the tape subroutine renamed with `mapO`; the game is a
  reference, the subroutine (named at `TapeOp`) is written out in place, the claim is accepted
  and decodes back, also under a local instance numbering the ports the other way, and the
  readback test fails on another program.

`CaliperConcrete/Axioms.lean` pins `#print axioms` for the encoding theorems,
`ConcreteProgram.extract`, `ConcreteRuntime.program`, `Spec.Holds.probTriple` and the claim
theorems (`propext`, `Classical.choice`, `Quot.sound` only), and scans every theorem and
definition of the library, the generated `witness_eq` and `witness.digest` included.

The first design's measurements, on the same encoder and kernel check (outside the test suite):
64 and 256 generated chunks (8 instructions each) both take about 134 ms per chunk at the same
peak memory, so the cost is linear and the memory does not grow; naming a 2,000-instruction line
takes about 9 s, mostly the kernel; a chain of named programs, each adding one instruction to the
previous, costs about 18 ms per step for 100 and for 400 steps.

## Limits and open points

- **`Stmt.tree` itself.** Running `Stmt.tree` on a shared value still
  expands the sharing; `concrete_program` does not run it, and the kernel's check of it keeps
  the sharing.
- **Kernel hashing.** Each new node costs a SHA3 evaluated by the kernel (`decide` per node in
  `Witness.register`), a few milliseconds each; it dominates every step above. A million
  distinct instructions would take hours. This is Concrete's proof of digests, not this design.
- **Whole-program passes outside building.** `#check_claim`'s axiom collection walks every
  declaration the claim depends on, so checking a claim costs the whole program once (checking
  every intermediate claim would be quadratic), and for an oracle program the whole proof of its
  specification. `Stmt.ofDag?` materializes the program, shared, for a consumer that wants
  it.
- **Depth.** `seq` is binary, so `n` straight-line instructions give a tree of depth `n`.
  4,000 worked at default limits; the limit was not searched. Naming parts keeps each tree shallow.
- **Decoder.** `Stmt.ofTree?` is a left inverse, not a validator: it accepts `[0]` as well as
  `[]` for zero, and leading zero bytes, reduces an immediate modulo `2 ^ w`, and splits a call's register leaves at the
  announced length whatever their number. A claim's tree is always the canonical encoding (the
  claim says `c.tree = t`); a tree from elsewhere should be re-encoded and compared.
- **Word width and port type.** The tree records neither `w` (`imm 0 255` has the same tree at
  widths 8 and 64) nor `ι` (port codes are numbers; the meaning of a code is the `Encodable`
  instance's). The claim's type fixes both, with the instance the verifier's `Spec` elaborates
  with. A standalone artifact should carry them.
- **Memory metric.** The memory bound is `ProbSpaceTriple`'s: net and peak buffer growth
  relative to the initial state. It does not count registers, an oracle implementation's hidden
  state is outside it, and freeing then reallocating the same amount stays within a zero bound.
  Caliper's `SpaceBound` (with registers) or `Stmt.AllocFree` are the alternatives if those
  matter; `Spec` would need a field for them.
