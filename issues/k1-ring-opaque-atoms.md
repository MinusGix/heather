---
title: "ring on Nat: function calls as unknowns, and equations"
status: open
labels: [k1, tactics, lost-in-cutover]
area: tactics
milestone: [tac-arith]
created: 2026-12-21
updated: 2026-12-24
---

`ring` on `Nat` refuses a goal that mentions a function:

```heather
theorem t(f: Nat → Nat, k: Nat): 2 * (f(k) + 1) = 2 * f(k) + 2 { by ring }
```

    error: ring expected a Nat polynomial

The same goal passes on `Int`, on words, and in any `CommRing`, and here `by omega` proves it. With a product such as
`f(k) * (k + 1)` neither does. `ring(h)`, which uses an equation, fails on `Nat` too: "`ring` can use equations for a type
with a `CommRing` instance, and there is none here". The old `ring` did both.

What isn't `+`, `*`, `^` or a number should be an unknown, the same term twice being the same unknown. Then
`next` in `examples/first-steps/sums.hthr` needs no extra lemma, and the note in the proof guide can go.
