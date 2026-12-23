---
title: Checking a block of n lets costs far more than n
status: closed
labels: [elaborator,performance,sharing]
area: language
created: 2026-12-22
updated: 2026-12-23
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
exponential.

## What was at fault

Four walks, all fixed on 2026-12-23:

- The fast kernel remembered the types of closed terms only, so it checked the value of a `let` again at each use.
  `infer_value` now remembers open terms too, by the environment they are in.
- `spell_in`, which numbers terms so that the kernel can compare them, did the same. This one made a chain of
  `match`es cost twice as much with every `let`.
- `closed_block` wrapped the rest of the block in `(λ _: T. rest)(value)` for each `let`, so everything after it was
  one binder deeper and was copied. Now the rest is under two binders per block, and the values under none.
  ([[discarded-let-values-nest-binders]], in the previous toolchain, wrote the type of the rest at each `let`
  instead. Here that type is often a large statement, and the small kernel then gave up on eight more theorems.)
- The value of a `let` kept its solved holes, and each use filled them in again, through all the values before it.
  They are now filled in when the `let` is made.

100 to 800 `let`s of either kind above now cost in proportion to their number. `crates/k1-corpus/tests/growth.rs`
has them as `word arithmetic` and `choices in a row`. The small kernel still checks a shared part once per use:
[[small-kernel-repeats-shared-terms]].

[[let-sharing-workarounds-remeasure]] is about the previous kernel, where a `let` became one node.

## Done when

200, 400 and 800 `let`s check, in time that grows like their number.
