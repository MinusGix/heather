---
title: A match that changes a variable doubles the kernel's work each time
status: closed
labels: [k1,performance,kernel,sharing]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A `match` whose arm has a variable of its own doubled the kernel's work each time:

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

9 of them checked in no time, and 12 didn't.

## Why

K1 has no `let`, so a value is written out at each use. The state after a `match` has the old `t` in both arms:

```text
match o { Some(v) => t + v, None => t }
```

In the first arm there is a variable more. The kernel remembered the type of an open term by the environment it is in (`infer_value` in [judge.rs](../crates/k1-arena/src/judge.rs)), and these are two environments. The old `t` is such a `match` again, and so on: `2ⁿ`.

## What helped

**The kernel remembers a type up to the innermost variable that the term mentions.** `t` doesn't mention `v`, so it is known in both arms. The kernel never uses the number of a variable twice, and its type stays with the number. So the innermost variable fixes everything outside it, too: the other variables of the term, their types, and what those mention.
A term has another spelling at each depth (`Var(1)` becomes `Var(2)`). That makes `n²` and not `2ⁿ`.

It changes the trusted kernel, and Minus said yes to that on 2026-12-24 (question 100). [How it works](../docs/kernel/k1-fast-kernel-design.md) stands in the kernel's design. A test works out every remembered type of the library again, wherever its term comes up in another context, and finds the same.

**Not:** a variable for the old `t` around each `match`. Then `t` is there once, but the arms don't know its value anymore, and proofs in them that need it fail.

## Done when

40 such `match`es check, and "matches that change it" grows like the others.

## Log

- 2026-12-24: done. 40 `match`es take 49,000 kernel steps and 80 take 196,000, and 12 took 240,000. The small kernel still repeats shared terms, which is [its own issue](small-kernel-repeats-shared-terms.md).
- 2026-12-24: The elaborator's own steps for this no longer double: `mentions` walked a shared value once for each use. The kernel's still do.
- 2026-12-24: this issue was about blocks first. An `if` with a `let` in it, or one that changes two variables, doubled the work too. The result of a block was one level deeper than the values in it: `(λ _: u64. t * 2 + t)(t * 2)`. Now `closed_block` ([block.rs](../crates/elab-v2-arena/src/block.rs)) writes the result as one more argument,
  `(λ x: u64. λ _: Unit. x)(t * 2 + t)(lets)`, and 80 in a row check. The growth test has "lets in ifs" and "ifs that change two" for it. The previous toolchain had come to the same form ([its page about blocks](../docs/language/let-and-blocks-design.md), section 11).
