# Wave 9 · iteration, data and machine operations

Wave 9 adds **26 distinct lib/std sources** to the 111 in Waves 1–8 for
**137 cumulative library sources**. Each port checks the slice listed
below. The count excludes support and entry. It follows the wave series,
so earlier standalone corpus examples inspired by sorting and transition
systems are outside the baseline.

The 28-file entry closure contains 536 lines, 152 source declarations
(including 95 theorems, excluding imports and directives), 230 exported
roots, 274 globals and 139315 wire bytes. The test checks source paths,
earlier basenames and directory-prefixed names, per-file theorem counts
and the reachable set. It elaborates in discovery order with elab-v2-arena
and independently checks the complete stream with `k1::wire::replay`.
There are zero axioms, zero `sorry` and zero `defer()` calls. Only syntax
placeholders marked as generation directives skip the AST axiom check.
All exported declarations and replayed globals are checked.

## Source map

Paths below are relative to `lib/std/` with the `.hthr` suffix omitted.
The corresponding Wave 9 file uses the same basename.

| Source | Verified slice and specializations |
|---|---|
| algebra/algebra_rel | Binary congruence and singleton and absorbing laws for Boolean product folds |
| algebra/difference | Two-step telescoping for nonnegative differences represented by additive gaps |
| algebra/fixpoint | Nat iteration and preservation of a fixed point for every count |
| algebra/morphism | Positive Nat maps zero, one and addition to Boolean zero, one and sum |
| algebra/pcm | Bounded Nat addition, compatibility symmetry and validity under decreasing updates |
| algebra/pcm_share | Half units with capacity two, join symmetry and exclusivity of a full share |
| algebra/semiring | Boolean zero laws and left distribution, linked multiplication class |
| core/clone | Exact element copies preserve an arbitrary list by induction |
| core/loop | Countdown with a two-unit step, measured equation and agreement with iteration |
| core/when | Evidence-carrying presence, option conversion and fallback selection |
| data/collection_api | List length instance and optional indexed read with head, tail and end laws |
| data/sorting | Nat insertion sort, length preservation and a reversed pair |
| itree/itree | Event-free return, silent step and cut, with right identity of bind |
| itree/itree_state | Get and put continuations with Nat responses, using zero for unit |
| itree/itree_trace | State trace length counts answers and excludes pending calls |
| machine/layout | Layout extensionality, byte-aligned extension size and containment |
| machine/list_path | Optional list prefix, short input, single byte and full-length retrieval |
| machine/memory | Functional Nat cells, read after write, unrelated reads and overwrite |
| machine/path | Validity from optional reads and invalidity at sequence end |
| machine/stored | Single-cell byte codec on Nat lists, size, default and round trip |
| machine/word_repr | Injectivity from decoding both inputs, instantiated at the byte codec |
| parser/diagnostics | Conditional commitment preserves expectations and sets the retry flag |
| relation/transition | Deterministic total Nat step, zero and one steps, extension and unique result |
| text/decimal | ASCII digit bounds and injectivity, single-digit output with newline |
| text/regex | Nullability over all six constructors and empty-string laws |
| text/utf8 | Nat payload offsets, byte bounds and separation of continuation and two-byte lead ranges |

Entry uses the imported `Multiply` designation to connect sequence
nullability to Boolean product. It uses `simp()` with the registered
iteration equation, a proof by `apply(...)` in fixpoint, and a `calc`
expression relating the loop to iteration. Transition uses `by calc`.
Arithmetic ports use `omega()`. Layout and diagnostics call generated
`ext` and `decidable_eq` respectively. The sort consumer transports the
end-of-list read across the length theorem.

## Reproduction

From the workspace root, run

```sh
scripts/test -p heather-k1-corpus --test wave9
```

`scripts/perf` measures how long checking takes (perf/README.md).

## Wave 10 friction

- Direct arena elaboration succeeded while a cold modular build failed
  with a type mismatch at the first gap proof passed to `sub_add_sub`.
  Installing arithmetic in shared support via `by omega` and `by calc`
  made both paths pass. Isolate the role of helper ordering before
  removing those shared lemmas.
- Subtraction in the direct Nat difference body reported an unsupported
  expression. The gap formulation explicitly assumes nonnegative steps.
  General signed group differences remain open.
- Matching directly on the comparison inside the insertion proof left
  a mismatched branch goal. Factoring out `place` and proving its length
  for either Boolean supplies the needed induction step.
- Omega rejected the wrapped digit goal. The linear statements expose
  the offset. Conversion of the UTF-8 separation proof hit a depth limit
  with large constants on the left of addition. Putting the variable
  first worked. These Nat models do not establish word overflow behavior.
- The measured countdown proof uses its generated equation for all counts.
  The separate version with the result in an argument is checked at zero and
  three iterations for arbitrary starting values.
- A temporary nested probe in entry failed with
  `cannot prove nested_probe_eq: recursive call under unsupported binder`.
  A mutable parameter instead of the local variable was rejected earlier
  with `mut parameter with decreases is not supported yet`. It works
  since `while` is the library loop (`crates/k1-cli/tests/loops.hthr`). Both original termination proofs
  are unchanged.

```text
fn nested_probe(n, x: Nat) -> Nat decreases n {
    var m := x;
    while m > 0 decreases m {
        m = m - 1;
    }
    match n {
        Zero => m,
        Succ(k) => nested_probe(k, m),
    }
}
```
