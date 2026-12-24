---
title: ground doesn't see what an instance has determined in its goal
status: closed
labels: [elaborator,tactics,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-24
updated: 2026-12-24
---

`ground` reads its goal before an instance has filled the holes in it, and `omega` after that:

```heather
import std::num;
import std::tactic::ground;

// `n` determines `body`.
class Shape(n: ℕ, body: ℕ → ℕ) {}
instance Shape(0, λ x => x + 1) {}

theorem about(n: ℕ, { body: ℕ → ℕ }, inst shape: Shape(n, body), grows: ∀ x: ℕ, x < body(x)): 0 = 0 { Refl() }

theorem a: 0 = 0 { about(0, grows = λ x => by omega) }      // checks
theorem b: 0 = 0 { about(0, grows = λ x => by ground) }     // error: ground: the goal isn't known in full: x < ?0
```

It is the same if the goal comes from `apply about(0);`.

`omega` looks for the waiting instances first (`set_aside` in `crates/elab-v2-arena/src/instance.rs`). `ground` could do that too, or better `goal_by` in `goals.rs`, before anything is checked against the goal. Then `match`, `rw` and names see the goal in full as well.

## Where it was met

`Loop::reads` (`lib/std/loop.hthr`) needs the rounds of the loop as a function. Today it finds them with the argument `same: l = Loop::each(body)`, for which everyone writes `Refl()`. A class `Loop::Each(l, body)` finds them as well, without the argument, and the statement checks. But then the goal about a round has `?32` in the place of the round when `ground` gets it, as in the proof of `cat_does` in `examples/loops-sketch/cat.hthr`.

## Done

2026-12-24. Every tactic looks for the instances first if its goal has a hole (`run_tactic`), and so does a goal after `apply` (`goal_by`). `Loop::reads` finds the rounds with the class `Loop::Each`, without `Refl()`.
