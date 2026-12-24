---
title: A let or a second change inside an if doubles the small kernel's work each time
status: open
labels: [k1,performance,elaborator,sharing]
area: language
created: 2026-12-24
updated: 2026-12-24
---

An `if` that changes two variables, or has a `let` of its own, doubles the work of the small kernel each time. Until
2026-12-24 it was the same for the fast one, and `heather check` refused this:

```heather
fn f(x, y: u64) → u64 {
    let mut t = y;
    if x == 0 { let u = t * 2; t := u + t; }
    if x == 1 { let u = t * 2; t := u + t; }
    …                                          // 20 of these
    t
}
```

```text
error: the kernel ran out of steps before it could decide this declaration
```

12 of them check in no time, 20 don't. The code that the reader makes from it would be small: 20 tests, multiplications and additions.

## Why

The arm is a block, and K1 has no `let`. `closed_block` ([block.rs](../crates/elab-v2-arena/src/block.rs)) writes it as

```text
(λ _: u64. t * 2 + t)(t * 2)
```

so that the kernel also looks at values that nobody uses, and the reader sees the `let`s in their order. So the old `t` is there at two depths. The kernel remembers the type of an open term by the environment it is in (`infer_value` in [judge.rs](../crates/k1-arena/src/judge.rs)), and each `λ`
is a new environment. The old `t` is an `if` with such a block again, and so on: `2ⁿ`.

A block that ends with the value of its last `let`, such as `{ t := t + 3; }`, is now just that value. So the most common `if` is no longer a problem, and 100 in a row check. (`depends_on` in the elaborator had the same growth and is fixed too.)

## Two ways out

1. **Write the result as one more argument:** `(λ _: Unit. λ z: T. z)(before)(t * 2 + t)`. Then everything in a block is at the depth of the block. It needs the type `T` once per block, which is long for proofs. The previous toolchain wrote it for each `let`, and the small kernel then gave up on eight more theorems. The reader has to take `let z = x; z` as `x`, or calls and loops at the end are no longer at the end.
2. **In the kernel,** forget what a term doesn't mention: a key with the values of the variables that occur in the term, and not the whole environment. `t` doesn't mention the new variable, so it would be known at each depth. This helps every term under a binder, and costs something at each lookup.
   It is right only if the key also fixes the types of these variables, and whatever those mention. In `k1-arena` it does: `fresh` gives each variable a number that is never used again, and `var_ty` belongs to the number. A key with positions would be wrong.
   The number of keys isn't constant, because a term has another spelling at each depth (`Var(1)` becomes `Var(2)`). That makes `n²` and not `2ⁿ`.

The second one is built in `k1-arena`: the fast kernel remembers a type under the context from the innermost variable
that the term mentions. [The design document](../docs/kernel/k1-fast-kernel-design.md#the-type-of-an-open-term) says why
that is enough.

## What is left

The small kernel (`crates/k1`) still doubles its work, so it gives up on such a program. Whether it should get the same is
open: it is meant to stay simple.

The elaborator doesn't double, but takes 6.5 times the steps for twice as many `if`s: 47,000 for 24 and 309,000 for 48. The old value is
written again at each depth. `claude/reader` writes an `if` without that binder, which makes this case linear.

## Done when

"lets in ifs" grows like the others in the elaborator, and in the small kernel too, or it is decided that the kernel doesn't have to.

## Log

- 2026-12-24: The elaborator's own steps for this no longer double: `mentions` walked a shared value once for each use. The kernel's still do.
- 2026-12-24: The fast kernel remembers types by the variables that a term mentions. 40 such `if`s check in 0.13 s, where 20 ran out of steps. A test works 12.8 million types of the libraries out again where they are found in another context, and none differs.
- 2026-12-24: Review of `claude/fast-kernel-types` by the kernel session: it may go in. By reading, a remembered type depends only on the variables that its term mentions and on what is outside of the innermost of them, and an environment is never shared by two variables nor changed. The same term in two places with different types, up to 140 binders deep, with one of the two claimed wrongly: refused each time, and the small kernel says the same (`crates/k1-arena/tests/contexts.rs`). 14 deliberate mistakes: a test notices each, and some of them would accept false claims. 175,983 damaged declarations of `std` with and without the change: no contradiction, and 16 that ran out of steps before are accepted by both with more. The full suite passes, and there each remembered type is worked out again.
- 2026-12-24: Review of question 104 (`ccb25fe4b`, a call is remembered from the innermost variable that it mentions) by the kernel session: it may go in. By reading, a term gets to its environment only by looking up a variable that is written in it, and the entry, what is outside of it and the universes of an environment are never written again. Five more deliberate mistakes, each of which makes the kernel accept a false claim: a test notices each. 131,988 damaged declarations of `std` with and without the change: no contradiction. 19 ran out of steps before, and are accepted by both with more. 12.1 million types of `std`, `x86` and `native` are the same when they are worked out again without any remembered call, so the two memories don't cover for each other. The full suite passes.
