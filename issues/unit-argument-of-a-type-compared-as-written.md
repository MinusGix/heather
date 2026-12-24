---
title: A proof of `P(())` is refused for `P(v)`, though `v: Unit` can only be `()`
status: open
labels: [elaborator,ergonomics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;

theorem same(v: Unit, P: Unit → Sort): P(()) = P(v) { Refl() }                 // checks
theorem use(v: Unit, P: Unit → Sort, h: P(())): P(v) { h }                     // error: type mismatch
//                                                                                expected: P(v), found: P(())
theorem pair(v: Pair<ℕ, ℕ>, P: Pair<ℕ, ℕ> → Sort, h: P((v.fst, v.snd))): P(v) { h }   // checks
theorem number(f: ℕ → Unit → ℕ, v: Unit, h: f(1, ()) = 2): f(1, v) = 2 { h }          // checks
```

There is one value of `Unit`, and both the kernel and the elaborator know it: `same` checks, and so does `number`. Only when `P(…)` is itself the type that a proof is given for are the arguments compared as they are written. For pairs that works.

*Where it came up:* `lib/std/cost/native/function.hthr`. A list of arguments is a nest of pairs that ends in a value of `Unit`. A theorem for every such list has a variable there, and one that takes the arguments one by one has `()`. `each_from` and `code_time_le` go through `along(P, Refl(), h)` for that.

## Done when

`use` checks.
