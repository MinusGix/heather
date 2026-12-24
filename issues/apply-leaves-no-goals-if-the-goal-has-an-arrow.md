---
title: apply leaves no goals if what is to be proved has an arrow
status: closed
labels: [elaborator,proofs,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

`apply f;` leaves a goal for each argument that is missing, unless what is to be proved is an implication or a `∀`:

```heather
import std::core;
import std::num;

theorem twice({ P: Sort }, one: P, two: P): P { one }

theorem arrow(a: ℕ, h: a = 1): a = 2 → a = 1 { apply twice; ?one := λ _ => h; ?two := λ _ => h; }
```

```
error: type mismatch
expected: a == 2 -> a == 1
   found: ?0 -> ?0 -> ?0
```

## Cause

`with_goals` in `crates/elab-v2-arena/src/goals.rs` checks the call against the goal. A call without its last arguments is a function, and a function is what an implication asks for. So nothing is left out, and then the types don't fit.

## Where it hurts

A loop that keeps something *under a condition*, as in [cat.hthr](../examples/loops-sketch/cat.hthr): `λ _ now => now.fine = true → now.errors = errors`. There the proof uses `have kept := Loop::each_keeps(…, start = …, round = ?round)`.

## A way to do it

After `apply`, the call should have all its arguments: what is missing up to the *declared* result of `f` becomes a goal. If that doesn't fit, try the call as it stands, so that `apply f` for `f: A → B` and a goal `A → B` still works, or says that nothing is left.

## Done when

`arrow` checks, and `cat_is_quiet` uses `apply`.

## Done

2026-12-24. If the call doesn't fit the goal as a function, what is missing up to the declared result becomes a goal (`call_for` in `goals.rs`).
