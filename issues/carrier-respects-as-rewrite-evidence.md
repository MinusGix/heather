---
title: rw along ≈ at Rat, and through every operation of a number type
status: open
labels: [setoids, stdlib, rewrite, reals, lost-in-cutover]
area: mathematics
milestone: [tac-general]
created: 2026-11-08
updated: 2026-12-24
---

`rw(h); …` replaces `x` by `y` along `h: x ≈ y` at any class `K`, but not at the rationals:

```
import std::num::rat::field;

theorem c<K: OrderedField>(x, y, z: K, h: x ≈ y, g: y < z): x + 0 < z + 0 { rw(h); by linarith }
// checks

theorem b(x, y: Rat, h: x ≈ y): x * x + 1 ≈ y * y + 1 { rw(h); by ring }
// error: rw can't change `x` to `y` in `x * x + 1`: no theorem says that this respects `≈`.
// One that does can be added with `register rw name;`
```

The theorems are registered for the class operations (`register rw AddCommMonoid::add_congr;`
in `lib/std/algebra/ring/classes.hthr`). `Rat` is an instance of those classes, so they
should serve it too. The advice in the message doesn't help either: after `register rw` for a theorem about `rabs`,
`rabs(x) + 1` still gives the same error.

The previous library could cross `+` and `*` at `Rat`, `CReal` and `Dyadic`. The rest was
missing there too: the absolute value, division, inverse, powers, square root, `exp`. Each had
a plain theorem (`abs_respects`, `neg_respects`, …), and proofs built the congruence by hand.
The old library had about 3,100 uses of the `same_trans`, `same_sym` and `respects` family
(`docs/surveys/stdlib-math-awkwardness-survey.md` §3).

## What should happen

- Both examples check, for `+`, `*`, `-` and powers at every instance of the classes.
- Each type's own functions are registered next to their theorem: `rabs`, `cabs`, `cneg`,
  `csqrt`, `exp_rat` and the others.
- An operation that doesn't respect `≈`, such as the denominator, still gives the error.

Then remove the hand-built congruences from one file, for example
`lib/std/float/elementary/exp_law.hthr`, as the test. `grind` can't do it either
([[egraph-setoid-path-algebra]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/carrier-respects-as-rewrite-evidence.md`.
