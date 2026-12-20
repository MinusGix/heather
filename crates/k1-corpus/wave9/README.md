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

## Release measurements

Run from the repository root with Bash and Rust installed.

```sh
cargo test -p heather-k1-corpus --test wave7 --test wave8 --test wave9 -- --test-threads=4
cargo clippy --no-deps --all-targets -p heather-k1-corpus -- -D warnings
cargo test --release -p heather-k1-corpus --test wave7 --test wave8 --test wave9 -- --ignored --nocapture --test-threads=1
```

Base `44b9d678a`, Linux x86-64, Intel Xeon Platinum 8573C, four CPU
equivalents by quota, rustc 1.100.1 (20ddd0171 2026-11-25). The before
rows were measured on that base before importing termination. To reproduce
them run the release command there with just Waves 7 and 8. All rows
discard one complete warmup and report per-column medians of five rounds.
Each round starts with a fresh source copy and empty segment cache.
OS caches were left alone. Timings are wall milliseconds on a shared
host. Small differences, especially warm times, can reflect host variation.

| Closure | Files | Cold | Warm | Opaque | Register | Replay | .k1s bytes | .k1r bytes | Peak KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 before | 20 | 957.546 | 18.169 | 16.265 | 20.133 | 146.065 | 244039 | 243 | 3016 |
| 7 merged | 21 | 1492.616 | 14.003 | 25.043 | 17.677 | 237.657 | 288036 | 243 | 3168 |
| 8 before | 22 | 655.234 | 14.892 | 66.227 | 62.336 | 69.298 | 231621 | 467 | 2884 |
| 8 merged | 23 | 1139.857 | 13.446 | 67.688 | 71.634 | 166.877 | 273948 | 467 | 3076 |
| 9 | 28 | 1222.781 | 16.828 | 60.313 | 64.113 | 172.231 | 273937 | 559 | 3116 |

Wave 9 used 274496 bytes on disk and reached 188.1 wire roots/s cold.
The highest measured Wave 9 replay peak was 3144 KiB. Including termination
increased cold and replay times for both prior waves. Their timed edits
still target bitvec_concat and repetition respectively. After timing, each
driver also replaces the zero-iteration proof in termination with an
application of order_refl. Only termination rebuilds, its proof hash
changes, its interface stays fixed and a further warm reload rebuilds
zero while preserving the new hash.

Cold rebuilds every file. Every warm reload rebuilt zero. Each opaque
edit and each subsequent unrelated registration rebuilt only the edited
file. The driver times `build_file` and then checks the project with
both kernels and reloads registry sidecars outside the timer. Disk sizes
sum cold file lengths. A fresh child reads the original entry wire, times
only replay and reports Linux VmHWM including its input buffer.

Wave 9 changes `iterate_once` from `apply(iterate_step, 0, f, x)` to
`Refl()`. The proof hash changes with an identical interface. The next
edit appends `register grind iterate_once;` alongside the simp rule.
The registry grows by one and the edited proof hash stays fixed.
Only fixpoint rebuilds, including when transition uses its opaque proof.
The benchmark checks that entry read the Multiply class. This measures
an unused registration, leaving invalidation of queried rules open.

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
  The separate decreasing loop is checked at zero and three iterations
  for arbitrary starting values. No general imperative-loop invariant is claimed.
  The formatter normalizes `decreasing` to `decreases` on the loop.
- A temporary nested probe in entry failed with
  `cannot prove nested_probe_eq: recursive call under unsupported binder`.
  A mutable parameter instead of the local variable was rejected earlier
  with `mut parameter with decreases is not supported yet`. This reproducer
  remains outside the passing corpus. Both original termination proofs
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
