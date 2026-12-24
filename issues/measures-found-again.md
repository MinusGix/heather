---
title: "Find why a recursion ends without `decreases`"
status: closed
labels: [recursion, elaborator, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Many recursions end for a reason that anyone can see, and `decreases` only repeats it. Today it has to be written each time:

```heather
fn up(i, n: Nat) → Nat { if i < n { up(i + 1, n) } else { i } }
fn gcd2(a, b: Nat) → Nat { if b = 0 { a } else { gcd2(b, a % b) } }
```

    unknown name `up`
    unknown name `gcd2`

The old checker found the measure of `up` (`n - i`, from the test), of `gcd` (`b`), of `merge` on two lists (the sum of the lengths, since neither gets smaller at both calls) and of Ackermann's function (first `m`, then `n`). It tried a short list: each parameter, its length, the difference in a test above the call, the sum of two, and pairs.

## What should happen

If there is no `decreases` and the recursion isn't on a part of a parameter, the checker tries that short list with the same proof search that a written measure uses. The first that works is taken. If none works, the message says which it tried and asks for `decreases`. A tool that shows types could show the measure it found.

A wrong guess can't do harm, since the kernel checks each condition. The order of the list has to be fixed, so that a proof using `f_eq` doesn't change.

The old code for this was short: `git show legacy-final-2026-12:crates/elab/src/measure_inference.rs`, 174 lines.

## Done when

`up`, `gcd2`, `merge` and `drop_eq`/`runs` from the old tests (`git show legacy-final-2026-12:lib/_tests/std/core/measure_inference_tests.hthr`) check without `decreases`. Pairs as measures are in [[well-founded-order-combinators]].

## Log

- 2026-12-24: Done, in `crates/elab-v2-arena/src/recursion.rs`: `up`, `gcd2` and `merge` check as they stand. Ackermann's function needs a pair as its measure: [[well-founded-order-combinators]].
