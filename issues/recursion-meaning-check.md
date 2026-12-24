---
title: Check that a recursive function satisfies its own equation
status: open
labels: [recursion, elaboration, soundness-of-meaning, lost-in-cutover]
area: language
created: 2026-11-02
updated: 2026-12-24
---

When the elaborator compiles a recursion wrongly, the kernel accepts it: the result is a good term for another function, and `Refl()` then proves false equations about the source. This is the only kind of elaborator mistake that the kernel can't catch.

It happened with `half` in [[fn-recursion-means-the-function]], where the name was looked up in the library. That is repaired. The three wrong programs of the old checker come out right now (`u(1, x) = x + 11`, `v2(1, [3, 0, 4]) = 2`, tried on 2026-12-24).

A recursion with `decreases` gets a checked equation, `f_eq`. A recursion on a part of a parameter gets nothing.

## What should happen

For each recursive function the kernel checks `f(C(…), x) = body` for every constructor `C`, with the calls in the body meaning `f`. A good compilation computes to the same value on both sides, so it costs one comparison for each constructor. A wrong one is refused at the definition.

The old checker had this as `heather check --meaning-check`, off by default because the comparison doubled the time of a check. Most of that cost came from how it represented types, which is gone. A run over the whole old library found no difference, and two mistakes in the check itself: a parameter with the same name as the function, and a body with a local helper.

The name in the body has to be bound to the function before anything else is looked up. If the check used the same lookup as the compilation, it would have missed `half`.

## Done when

A test makes the elaborator compile a recursion wrongly on purpose, and the definition is refused. The library passes, and the cost is recorded.

The text before the move to K1: `git show legacy-final-2026-12:issues/recursion-meaning-check.md`.
