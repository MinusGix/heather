---
title: A row of ifs or matches that change a variable doubles the small kernel's work each time
status: open
labels: [k1,performance,kernel,sharing]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Each of these doubles the work of the small kernel (`crates/k1`). Until 2026-12-24 it was the same for the fast one, and `heather check` refused 20 of the first or 12 of the second:

```heather
fn f(x, y: u64, o: Option<u64>) → u64 {
    let mut t = y;
    if x == 0 { let u = t * 2; t := u + t; }           // 20 of these
    match o { Some(v) => { t := t + v; }, None => {} } // or 12 of these
    …
    t
}
```

```text
error: the kernel ran out of steps before it could decide this declaration
```

Now 40 of either check in no time.

## Why

K1 has no `let`, so a value is written out at each use. The state after a `match` has the old `t` in both arms:

```text
match o { Some(v) => t + v, None => t }
```

In the first arm there is a variable more. A kernel that remembers the type of an open term by the environment it is in sees two environments. The old `t` is such a `match` again, and so on: `2ⁿ`.

An `if` with a `let` was the same, since the arm is a block, and a block was written `(λ _: u64. t * 2 + t)(t * 2)`.

## What was done

1. **A block's value stands beside its `let`s,** and not one level deeper: `(λ x: u64. λ _: Unit. x)(t * 2 + t)(lets)`. `closed_block` ([block.rs](../crates/elab-v2-arena/src/block.rs)) writes it so. Then the elaborator's work grows with the number of `if`s, too. Before it wrote the old value again at each depth, and twice as many `if`s took 6.5 times the steps. The previous toolchain had come to the same form ([its page about blocks](../docs/language/let-and-blocks-design.md), section 11).
2. **The fast kernel remembers a type under the context from the innermost variable that the term mentions,** and a call too. [The design document](../docs/kernel/k1-fast-kernel-design.md#the-type-of-an-open-term) says why that is enough. This helps the `match` as well, whose arms really have a variable more.

The growth test has "lets in ifs", "ifs that change two" and "matches that change it" for it.

## What is left

The small kernel still doubles its work, so it gives up on such a program. Whether it should get the same is open: it is meant to stay simple.

**Not:** a variable for the old `t` around each `match`. Then `t` is there once, but the arms don't know its value anymore, and proofs in them that need it fail.

## Done when

The three programs grow like the others in the small kernel too, or it is decided that it doesn't have to.

## Log

- 2026-12-24: The elaborator's own steps for this no longer double: `mentions` walked a shared value once for each use. The kernel's still do.
- 2026-12-24: The fast kernel remembers types by the variables that a term mentions. 40 such `if`s check in 0.13 s, where 20 ran out of steps. A test works 12.8 million types of the libraries out again where they are found in another context, and none differs.
- 2026-12-24: Review of `claude/fast-kernel-types` by the kernel session: it may go in. By reading, a remembered type depends only on the variables that its term mentions and on what is outside of the innermost of them, and an environment is never shared by two variables nor changed. The same term in two places with different types, up to 140 binders deep, with one of the two claimed wrongly: refused each time, and the small kernel says the same (`crates/k1-arena/tests/contexts.rs`). 14 deliberate mistakes: a test notices each, and some of them would accept false claims. 175,983 damaged declarations of `std` with and without the change: no contradiction, and 16 that ran out of steps before are accepted by both with more. The full suite passes, and there each remembered type is worked out again.
- 2026-12-24: Review of question 104 (`ccb25fe4b`, a call is remembered from the innermost variable that it mentions) by the kernel session: it may go in. By reading, a term gets to its environment only by looking up a variable that is written in it, and the entry, what is outside of it and the universes of an environment are never written again. Five more deliberate mistakes, each of which makes the kernel accept a false claim: a test notices each. 131,988 damaged declarations of `std` with and without the change: no contradiction. 19 ran out of steps before, and are accepted by both with more. 12.1 million types of `std`, `x86` and `native` are the same when they are worked out again without any remembered call, so the two memories don't cover for each other. The full suite passes.
- 2026-12-24: Both are on one branch, and the row of `match`es checks too.
