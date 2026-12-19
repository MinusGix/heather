# Three ports against def72bcab

**Update from the tactic integration based on a320f2f34.** The observations
below describe the original ports. The current files exercise local definitions,
recursive result arguments and [all four proof producers](../elab-v2/README.md#equality-proofs).
Ripple exposes the indexed folds directly. In isort, tally's explicit motive
keeps the predicate fixed so the recursive call matches the induction hypothesis.

The worst cost was making a fact visible twice. The kernel can check the
unfolded equation, yet the simplifier needs a second statement spelling out
the reduction. A local name can save typing in a program and lose the very
equation needed in its proof. Fix those before adding more proof syntax.

| File | Legacy source and claim retained | Scope cut |
| --- | --- | --- |
| [ripple](corpus/ripple.hthr) | [BitVec](../../lib/std/bitvec/bitvec.hthr), sum, majority, borrow, add/sub, outgoing flags. For every width and incoming bit, subtraction recovers the operand and the final borrow equals the carry. | Inline the vector carrier. Fold the first word instead of the width. Skip flag forcing and the bridge through unsigned naturals. The 8-bit wrap tests say nothing about 64-bit reduction cost. |
| [registers](corpus/registers.hthr) | [C0 High](../../lib/c0/c0_high.hthr), HExpr, compile_hexpr, RegsBelowEq and soundness. For any word type, locals, register file and destination, execution writes the evaluated value and preserves **every** lower register. The four operands really execute in sequence. | Virtual registers replace eight slots. Total unary and binary functions stand for reads, shifts and arithmetic. One four-argument function covers both selects. No memory faults, spill bounds, fuel, instruction encoding or x86 theorem. |
| [isort](corpus/isort.hthr) | [list_algos](../../lib/lang/list_algos.hthr) and [sorting](../../lib/std/data/sorting.hthr). Prove adjacent order and preservation of every Boolean tally, hence length and each multiplicity. | Nat only. Compare returns evidence for one direction, choosing Before on ties. No class search, stability or generic permutation relation. |

Counts are source roots, including opaque theorems. Each file stands alone.
The [harness](tests/corpus.rs) rejects axioms, replays both encodings and
compares formatted text on the second pass and wire bytes across passes.
The original comments and layout are not the formatter's canonical output.
The small failures below were run separately through parse_file and
Module::extend. Proposed spellings are design sketches.

## 1. Parsing boundaries — syntax-v2

A rejected spelling is evidence about this grammar, not proof of an LL(1)
conflict. Keep the parser independent of imports and previously declared
names. In particular the existing expression parser already uses precedence.

| Input | Observed result | Decision |
| --- | --- | --- |
| `fn List::foo<A>(x: A) -> A { x }` | Expected arrow at Scope. Removing the qualifier moves the error to Lt. | Keep plain declaration names. Put qualification on references and modules. |
| `fn f(x: List<Nat>) -> Nat { 0 }` | Expected expression at RParen, well past the offending angle bracket. | Use `List(Nat)` uniformly. Angle brackets compete with comparisons. Diagnose the likely legacy spelling without retrying the parse. |
| `fn f(a, b: Nat)`, `fn f({x: Nat})` | Expected colon at comma, identifier at left brace. | Keep typed binders and `implicit x: Nat`. Comma should always finish a parameter. |
| `(y: BitVec(n)) -> ...` in undo | Expected closing paren at colon. | Keep the explicit Pi introducer. The existing `Pi(\|y: BitVec(n)\| ...)` avoids guessing whether a parenthesis starts a binder. |
| `record BitVec(n: Nat) { bits: [Bool; n] }` | Expected declaration at record. Even `struct Point { x: Nat }` fails at Struct. | A reserved token alone buys nothing. Pick one record declaration and lower it to an ordinary family. The first failure says nothing about the array syntax. |
| `theorem t(x: Nat): x = x { refl }` | Expected semicolon at the opening brace. | Keep `==` for identity and `=` for bodies. Suggest `==` at the first equals. Unicode → already works. |
| `have h: x == x = Refl(); h` and `calc { x }` in a proof | Expected semicolon or closing brace at h and the opening brace respectively. | Use typed let for local proofs. Keep calculational syntax inside a delimited tactic. |

## 2. Inference and elaboration — elab-v2

* **A dependent let loses its equation.** In a theorem with goal `x == x`,
  `{ let y = x; Refl(y) }` fails with Var(1) versus Var(0). Returning y
  from an ordinary identity function works. In term.rs, block checks the
  tail with a fresh variable before applying the lambda to the value.
  This matters when naming the intermediate states in sound_hexpr. The
  nested execute calls are the cost. Also, `let y = match x { Zero => 0,
  Succ(i) => i }; y` needs `let y: Nat` even in a Nat-returning block.
* **Coverage and binding are different failures.** For a Nat, `Zero => 0,
  _ => x` parses but gets “expected constructor pattern”. Replacing the
  last arm by `Succ(Succ(k)) => k` gets “expected distinct field and IH
  names”, before coverage of one is considered. Underscores *in* fields
  work. HSelect has four ignored children followed by four induction
  hypotheses. One missing underscore can change how a reader counts them.
* **Motive inference works surprisingly far.** Removing all four explicit
  motives from ripple passed, including undo and borrow_after_add.
  Head and tail omit Nil. But with `x,y: V(n)`, returning y in the Nil
  arm of a V(n)-valued match on x leaves y at the old variable index
  while the goal becomes V(0). Return a function of y instead. That is
  why ripple takes the second word *after* the match, via a lambda.
  Similarly write_below quantifies over the changing file in its result.
* **Recursive over-application is inconsistent.** In write, replacing
  `write(k, shift(r), v)(i)` with `write(k, shift(r), v, i)` gave
  “K1 Mismatch” on **k**. The same four-argument spelling works in
  read_write when write is already defined. A direct recursive child
  works, whereas `f(f(i))` in a Succ(i) arm hits the direct-child check.
  Report the call boundary and expected recursive telescope.
* **Inference is useful when given structure.** Removing four explicit
  intermediate files from the sound_select call worked once the binders
  were implicit. Result evidence carries them all. No evidence here for
  arbitrary argument-order independence. A free A in `fn f(x: A) -> A`
  gives “unknown name”. Keep that error instead of silently binding typos.
* **Dot is not receiver search.** Even with `fn g(x: Nat) -> Nat { x }`,
  `x.g()` gets “expected record or codata”. A single-constructor Point
  with field x gives “unknown observation” for p.x. Sigma projections
  work, but pa.1 and pf.0 obscure which is preservation and which is a
  value. Likewise `x + 1` parses and gives “unsupported expression”.
  We used Succ explicitly. These tests establish no need for coercions.

## 3. Foundation — k1

No port needed new kernel rules. Register depth changes across calls but
the source child shrinks. Insertion and sorting are separate folds. Ripple
needs only one decreasing word even though both tails shrink together.
No mutual block or extra universe feature was necessary. That is a narrow
result, especially given the total memory abstraction.

There is a real accessibility family in [transition](../../lib/std/relation/transition.hthr).
This translation elaborated in isolation, including the dependent witness.

```text
inductive Acc(I: Sort, lt: I -> I -> Sort): I -> Sort {
    Intro(i: I, below: Pi(|e: Sigma(|j: I| lt(j, i))| Acc(I, lt, e.0))): Acc(I, lt, i)
}
```

That tests formation only. It does not establish a usable well-founded
recursor, Below generation or its computation laws. Test a decreasing
non-child algorithm before proposing a primitive. In contrast, after
`inductive L(A: Sort) { N, C(a: A, t: L(A)) }`, the strictly positive
nested `inductive Tree { Node(xs: L(Tree)) }` parsed and reached **K1
InvalidBlock**. None of the three ports depends on nested positivity.
A mutual tree/forest representation is worth testing before enlarging the
trusted checker.

## 4. Proof work — k1-tactics

Two failures explain some very unnatural code.

* Remove get and use plain register applications throughout sound_bin and
  its invariants. The rule `q.1(d, previous(d))` produces “K1
  Expected("constant-headed left side")”. The transparent identity wrapper
  get exists solely to make this a rewrite rule.
* Inline `by { simp(tally_insert(p, h, isort(t)), ih) }` in the Cons
  branch of tally_isort. It says “simp could not prove the equality”.
  Expose the two fold steps in tally_step and even the generic
  `simp(tally_insert, ih)` works. The kernel accepts that helper at the
  original goal. Similar explicit equations dominate undo_column and
  flag_step. Specializing bump_comm avoids a symmetric rewrite loop.

Four small external proof producers to try, in order. These are **local**
5–10× targets for repetitive blocks, not measured whole-file savings.
Emit ordinary checked terms through the tactic interface or a source
generator. No change to elaboration or trust is required to try them.

1. **Finite cases** on listed Bool variables, recursively emit matches
   ending in Refl. Each eight-leaf tree in digit and flag_eq becomes one
   invocation. Report the first non-reducing assignment.
2. **Frame** takes an ordered list of Result proofs. Generate previous,
   weaken and chain for each surviving register. The six earlier reads
   and four value projections in sound_select reduce to one list of
   four proofs. Reject a gap in destination order.
3. **Expose** reduces named folds one constructor deep on both sides,
   then invokes simp. Use the same kernel conversion to check the
   resulting equality. Target the entire tally_step helper and the
   repeated column equations. Never unfold an open recursive tail.
4. **Rewrite exact** takes a short ordered list of local equalities.
   Match the complete left term, including a variable head, and emit J
   under the selected context. No global indexing of variable-headed
   rules. Target the get workaround and manual transitivity chains.

## 5. Language changes worth implementing

| Today | Proposed | Semantics and implementation constraint |
| --- | --- | --- |
| `let y = x; Refl(y)` fails | Same text succeeds | Retain a local definition during conversion. Unfold on demand, share the value and lower to the existing lambda application. |
| `write(k, shift(r), v)(i)` | `write(k, shift(r), v, i)` | Consume the recursive header once, check the child, then pass the suffix to ordinary application checking. |
| `HBin(op, _, _, l, r)` | `HBin(op, _, _) with (l, r)` | Separate patterns from fold results with a keyword. Check both arities before bodies. Compile nested patterns by constructor columns and expand a final wildcard only over reachable cases. |
| `match x` plus a manually returned function of y | `match x generalizing (y)` | Abstract listed dependents in telescope order, reapply once. Give a missing-dependency diagnostic instead of speculative motive search. |
| `Sigma(...)`, `pf.0`, `pf.1` | `struct Result ... { value: ..., below: ... }`, `pf.below` | Generate a single constructor and transparent projections. Resolve fields from the known carrier only. Keep methods as plain calls. |

Start with local definitions and the recursive call split. Both have
two-line regression tests and need no grammar changes. For a self-hosted
parser keep the explicit binder and call delimiters. For the elaborator
prefer one deterministic lowering path with source spans over retries
that depend on which declarations happened to elaborate first.
