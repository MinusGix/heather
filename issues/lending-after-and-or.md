---
title: Lend on the right side of && and ||
status: open
labels: [elaborator,syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Lending on the right side of `&&` or `||` is refused:

```heather
fn two(n: &mut Nat) → Bool { step(&mut n) && step(&mut n) }
```

```text
error: `n` can't be changed here, since this may run later, more than once or not at all. Make the call a
statement of the block, or of an `if`, `match` or loop in it
```

Written as `if step(&mut n) { step(&mut n) } else { false }` it works.

For `&&` and `||` it is known when the right side runs: once, or not at all, after the left side. So `a && b` can be lowered as
`if a { b } else { false }` when `b` lends, and `a || b` as `if a { true } else { b }`. The refusal stays right for lambdas and for operators of a class.

It matters for calls that may be refused, such as taking memory from a heap in one's own hands
([memory design](../docs/native/memory-design.md), §15). A chain of four of them is four nested `if`s today.

## Done when

`&&` and `||` take a lending call on both sides, in programs, theorems and the condition of an `if` or `while`, or one of these is given up with a reason.
