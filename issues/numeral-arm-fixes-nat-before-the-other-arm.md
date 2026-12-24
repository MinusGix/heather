---
title: A number in the first arm of an if becomes a Nat
status: open
labels: [frontend,elaboration,notation,ergonomics]
area: language
created: 2026-11-12
updated: 2026-12-24
milestone: [none]
---

An `if` or a `match` whose type isn't given takes it from the first arm. If that arm is a
number, it becomes a `Nat`, and then the other arm is wrong:

```heather
import std::word;
fn pick(c: Bool, w: u8) → u8 { if c { 0 } else { w } }                          // checks
theorem t(w: u8, c: Bool, h: (if c { 0 } else { w }) = w): w = w { Refl() }     // type mismatch
```

```
expected: Nat
   found: u8
```

This happens wherever a statement repeats the body of a function. Writing the type helps, as in `(0: u8)`, or
putting the arm with a known type first.

## What would fix it

The number waits for its type until the other arms are read, as in `0 + w`, and becomes a `Nat` only if every arm is a
number. The other side of the equation is a second place that knows the type.

[[number-in-a-nested-generic-call-k1]] is the same problem with calls. One way of waiting should
serve both.

## Done when

The theorem checks as written.

The text before the move to K1: `git show legacy-final-2026-12:issues/numeral-arm-fixes-nat-before-the-other-arm.md`.
