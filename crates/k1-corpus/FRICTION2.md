# Four K1 ports on 2517c5735

| Source | LOC | Decls | Theorems | Axioms | Debug check (ms) |
| --- | ---: | ---: | ---: | ---: | ---: |
| [binary](corpus/binary.hthr) | 252 | 55 | 27 | 0 | 207.915967 |
| [control](corpus/control.hthr) | 284 | 53 | 25 | 0 | 93.164361 |
| [deque](corpus/deque.hthr) | 316 | 64 | 33 | 0 | 932.416298 |
| [rose](corpus/rose.hthr) | 259 | 51 | 26 | 0 | 151.355423 |
| **Total** | **1111** | **223** | **111** | **0** | **1384.852049** |

Physical lines by wc, including comments and blanks (1041 lines excluding
both). Declarations count source roots, so the mutual block counts once.
Theorems are opaque definitions, cross-checked against theorem lines.
These are four independent modules. The largest single environment here
has 64 user roots. This measures neither imports nor a 1111-line single file.

Reproduce with
`cargo test -p heather-k1-corpus --test big_port -- --nocapture --test-threads=1`.
One warm-build run, rustc 1.100.1, unoptimized. The first time per test
covers Module::extend_with on the original AST, including K1 checking and
collecting declarations in a fresh module. The second time is for formatted
input. Parsing, formatting, serialization and replay are outside both timers.
The digits record the observed durations, not repeatability. The [test](tests/big_port.rs)
checks counts, rejects axioms, replays both streams, compares replayed
signatures, universes and kinds, and requires byte-identical wire output
and an idempotent formatter. Source comments and layout need not survive.
All 15 package tests passed, including the 11 existing tests. All-targets
Clippy passed with warnings denied. No workspace-wide suite was run.

## Computation through accessibility

Keep Acc in the library. The first 41 lines of binary include the order,
well-foundedness and a reusable strong induction combinator. The adaptation
of [transition](../../lib/std/relation/transition.hthr) fixes the carrier to
Nat and curries the predecessor and its edge proof. Below is the dependent
function supplying results at all strictly smaller indices. The IH of Intro
already has exactly that type. No generated table or kernel rule was needed.

For n = k+1 the indexed split of k exposes q = floor(k/2). The call is
rec(q, bound(q)) or its weakened variant. This q comes from a computation,
not a recursive field of n. Keeping bound and wellFounded transparent makes
closed evaluation possible. The Code motive returns the digits and a
decoding equation together. A separate counting implementation proves
uniqueness, the other inverse, and independence of the chosen Acc witness
for the digits. That last argument is specific to this representation.
There is no general witness-independence or fixpoint equation here. The
adder works directly on digits and encodePlus connects it to unary addition.

Tiny sugar could fill the relation and expose the typed recursive callback
from a named well-foundedness proof. Keep the decrease proof explicit.
The real burden was arranging the indexed split and the result specification.
A new recursion keyword alone would save very little.

## Other ports and boundaries

* [C0 High](../../lib/c0/c0_high.hthr) supplies the structured command
  vocabulary. The optimizer folds arbitrary pure binary operations, selects
  constant branches, deletes false loops and removes leading skips. Same
  quantifies over every budget and store, comparing full Done stores or
  Timeout. iterCong fixes the body's budget while decreasing the remaining
  back edges and generalizing the next store. Each loop invocation gets its
  own budget, and a false guard can exit at zero. This differs from HStep.
  Naturals replace words. No calls, faults, heap, assembly or ABI claims.
* [Deque](../../lib/std/data/deque.hthr) retains the two-stack list model,
  both pushes and pops, reverse and polymorphic map. Pop proofs reconstruct
  the entire sequence from the view. Fusion and simulation cover maps and
  arbitrary edit scripts, including underflow. The port transfers a whole
  stack on a miss. Alternating ends can cost quadratic time. It omits cached
  lengths and balancing, so the source's complexity guarantees do not carry.
* Tree/Forest worked well for ordered trees. A single induction combinator
  duplicates three arms for the two entry points. Clients reuse it with
  distinct carriers, including Tree and Forest -> Forest for linear mirror.
  Involution, accumulator correctness and plugging a reflected zipper all
  check. The cost surfaces in forest-only proofs such as restoreAppend, where
  even an irrelevant tree needs a motive and a Node arm. I would use this
  representation again for a tree-specific API. It loses direct reuse of
  generic List operations. This example gives little reason to extend trusted
  positivity checking.

## Five remaining bottlenecks, in priority order

The following probes used the same debug build. Failed variants and
per-declaration profiling were temporary. None is a required failure test.

1. **Conversion depth on small closed inputs.** Replace the fiveDigits
   example by encode(63) equal to six nested One constructors around End.
   Refl gives K1 Depth. The independent count(63) fails the same way.
   Both pass at 31. Even value(encode(255)) == 255 proved by roundTrip(255)
   hit Depth, while the same application at 127 passed and plain 255 == 255
   reduced fine. This is not evidence for a special Acc limit. Report the
   exhausted conversion path before considering any limit change.
2. **Cost of open dependent conversion.** Timing intervals between accepted
   roots put deque's simulation alone at 503.806403 ms in one probe.
   Spelling out all three endpoints of trans still took 460.665703 ms
   in another run. The short term combines two open script folds, a
   higher-order IH and an abstract deque. Profile elaboration and kernel
   conversion separately here before attributing the cost to implicit search.
3. **Equality recognition under an induction motive.** In flipTwice the
   Frame arm with `by { expose(flipPath, siblingsTwice, ih) }` reports
   K1 Expected("equality rewrite rule") on ih. Passing that IH to flipFrame
   with an explicit equality domain works. Check the reduced type of local
   rules before rejecting them. The exact rewrite producer works inside
   the helper.
4. **Higher-order constructor parameters.** Using bare Intro in wellFounded
   left an unsolved relation hole at the zero arm despite the Acc(Lt, n)
   result and typed child lambda. Explicit @Intro(Lt, ...) worked for both
   arms. Propagating the expected family parameter here would help more
   than special syntax for this particular inductive.
5. **No residual goal on failed exposure.** In sumSound's One/Two column,
   `by { expose((sum, value), carry, ih(y), plusSucc, distribute) }`
   gave only "expose could not prove the equality". The manual proof needs
   congruence through successors and oriented equalities. Showing the two
   residual endpoints and which rules fired would distinguish a missed
   fold from an arithmetic mistake. A wrong carry alignment in the opposite
   column surfaced as an unsolved Nat hole on incEq.

The next useful experiment is a conversion trace on simulation and the
31/63 pair, with separate counters for elaborator and kernel work. The
timings above cannot identify the expensive reduction by themselves.
