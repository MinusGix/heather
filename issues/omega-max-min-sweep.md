---
title: Let omega replace the max and min lemma chains in the library
status: open
labels: [omega,tactics,cleanup]
area: tactics
milestone: [tac-arith]
created: 2026-11-09
updated: 2026-12-24
---

`omega` splits `max(a, b)` and `min(a, b)` on `Nat` by itself:

```heather
theorem t(a, b, c: Nat, h: max(a, b) < c): a < c { by omega }
```

So chains of `le_max_left`, `le_max_right`, `max_le` and the like, which only feed a bound to the next step, are one
`omega` now. Replace them module by module in `lib/std` where the result checks and isn't slower. A chain stays
when it is about a class with its own order, since `omega` knows only numbers.

The text before the move to K1: `git show legacy-final-2026-12:issues/omega-max-min-sweep.md`.
