---
title: Checking a block of n lets costs far more than n
status: open
labels: [elaborator,performance,sharing]
area: language
created: 2026-12-22
updated: 2026-12-22
---

A block with many `let`s costs far more than its length. Each value here is used twice by later ones:

    fn f(a0, a1: BitVec(64)) → BitVec(64) {
        let a2 = match BitVec::unsigned_lt_bit(a1, a0) { true => BitVec::add(a0, a1), false => a0 };
        let a3 = match BitVec::unsigned_lt_bit(a2, a1) { true => BitVec::add(a0, a1), false => a1 };
        …
    }

| `let`s | Elaborator | Kernel |
| ---: | ---: | ---: |
| 50 | 52 ms | 16 ms |
| 100 | 392 ms | 144 ms |
| 200 | `elaboration exceeded its limit (fuel)` | |

(2026-12-22, one run each, on a machine doing other work.) So twice the length costs eight or nine times as much.
200 `let`s of plain arithmetic (`let a2 = BitVec::add(a1, a0);` …) stop at the same limit.

This is without any tactic. Reading `f` into the compiler's language with `by read` is linear, and
for 100 `let`s takes less time than checking `f` itself.

`close_block` puts the value of a `let` in place of each use, since K1 terms have no `let`. The result has as many
distinct parts as the source, so a walk that remembers what it has seen stays linear. One that doesn't is
exponential. I haven't measured which walks are at fault.

[[let-sharing-workarounds-remeasure]] is about the previous kernel, where a `let` became one node.

## Done when

200, 400 and 800 `let`s check, in time that grows like their number.
