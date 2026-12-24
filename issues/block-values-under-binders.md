---
title: A let or a second change inside an if doubles the kernel's work each time
status: open
labels: [k1,performance,elaborator,sharing]
area: language
created: 2026-12-24
updated: 2026-12-24
---

An `if` that changes two variables, or has a `let` of its own, doubles the kernel's work each time:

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

The second one comes first. It changes the trusted kernel, and Minus said yes on 2026-12-24 (question 100). Before it is used, a test lets the kernel work out every remembered type again and compares the two. It stays only if it is clearly faster. The growth test has the program as "lets in ifs", and says when this is fixed.

## Done when

40 such `if`s check, and "lets in ifs" grows like the others.

## Log

- 2026-12-24: The elaborator's own steps for this no longer double: `mentions` walked a shared value once for each use. The kernel's still do.
