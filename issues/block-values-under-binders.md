---
title: A match that changes a variable doubles the kernel's work each time
status: open
labels: [k1,performance,kernel,sharing]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A `match` whose arm has a variable of its own doubles the kernel's work each time:

```heather
fn f(o: Option<u64>, y: u64) → u64 {
    let mut t = y;
    match o { Some(v) => { t := t + v; }, None => {} }
    match o { Some(v) => { t := t + v; }, None => {} }
    …                                          // 12 of these
    t
}
```

```text
error: the kernel ran out of steps before it could decide this declaration
```

9 of them check in no time, 12 don't.

## Why

K1 has no `let`, so a value is written out at each use. The state after a `match` has the old `t` in both arms:

```text
match o { Some(v) => t + v, None => t }
```

In the first arm there is a variable more. The kernel remembers the type of an open term by the environment it is in (`infer_value` in [judge.rs](../crates/k1-arena/src/judge.rs)), and these are two environments. The old `t` is such a `match` again, and so on: `2ⁿ`.

## What would help

**In the kernel,** forget what a term doesn't mention: a key with the values of the variables that occur in the term, and not the whole environment. `t` doesn't mention `v`, so it would be known in both arms. This helps every term under a binder, and costs something at each lookup.
It is right only if the key also fixes the types of these variables, and whatever those mention. In `k1-arena` it does: `fresh` gives each variable a number that is never used again, and `var_ty` belongs to the number. A key with positions would be wrong.
The number of keys isn't constant, because a term has another spelling at each depth (`Var(1)` becomes `Var(2)`). That makes `n²` and not `2ⁿ`.

It changes the trusted kernel, and Minus said yes on 2026-12-24 (question 100). Before it is used, a test lets the kernel work out every remembered type again and compares the two. It stays only if it is clearly faster. The growth test has the program as "matches that change it", and says when this is fixed.

**Not:** a variable for the old `t` around each `match`. Then `t` is there once, but the arms don't know its value anymore, and proofs in them that need it fail.

## Done when

40 such `match`es check, and "matches that change it" grows like the others.

## Log

- 2026-12-24: The elaborator's own steps for this no longer double: `mentions` walked a shared value once for each use. The kernel's still do.
- 2026-12-24: this issue was about blocks first. An `if` with a `let` in it, or one that changes two variables, doubled the work too. The result of a block was one level deeper than the values in it: `(λ _: u64. t * 2 + t)(t * 2)`. Now `closed_block` ([block.rs](../crates/elab-v2-arena/src/block.rs)) writes the result as one more argument,
  `(λ x: u64. λ _: Unit. x)(t * 2 + t)(lets)`, and 80 in a row check. The growth test has "lets in ifs" and "ifs that change two" for it. The previous toolchain had come to the same form ([its page about blocks](../docs/language/let-and-blocks-design.md), section 11).
