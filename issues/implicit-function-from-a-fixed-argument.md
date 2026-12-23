---
title: An implicit function is not found from its value at a variable
status: open
labels: [k1,elaborator]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

```
theorem use({ d: Nat → Nat }, x: Nat, h: d(x) == 0): d(x) == 0 { h }
theorem o(d: Nat → Nat, x: Nat, h: d(x) == 0): d(x) == 0 { use(x, h) }
```

is refused with `blocked conversion`. `use(d = d, x, h)` works, and so does a
hypothesis `h: ∀ x: Nat, d(x) == 0`.

The equation is `?d(x) = d(x)` with `x` already in scope, so `d` and the
constant function `λ _ => d(x)` both solve it. Lean takes `d`. If Heather
should too, the guess belongs at the end, when nothing else determines `?d`,
and it has to be the same guess whatever the order of the arguments.

- [ ] Decide whether to guess.
- [ ] Either way, the message should name the argument that is not determined.
