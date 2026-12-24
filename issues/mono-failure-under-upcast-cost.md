---
title: "mono: larger inputs give larger results"
status: open
labels: [tactics, performance, traits, lost-in-cutover]
area: tactics
milestone: [tac-general]
created: 2026-11-02
updated: 2026-12-24
---

`mono` proved that larger inputs give a larger result, one layer at a time: from `a <= b` and `0 <= c` it got
`a * c + d <= b * c + d`, also through sums, `max`, powers, inverses and functions that a module had registered. The old library used it 96
times, mostly for reals and floats. Today: ``unknown tactic `mono` ``.

| Goal | Today |
|---|---|
| `x <= y ⊢ x + 1 <= y + 1` | `linarith` |
| `a <= b, 0 <= c ⊢ a * c + d <= b * c + d` | `linarith` fails; `linarith(K.mul_le(h, g))` works |
| `(∀ i, i < n → f(i) <= g(i)) ⊢ K.sum(n, f) <= K.sum(n, g)` | the theorem by name: `K.sum_le(n, h)` |
| the last two together, or a power or an inverse around them | the theorems by hand, one inside the other |

`rw` along `≈` does the same walk, with theorems from `register rw`. `mono` is that walk for `<=` and `<`, where an argument may turn the
direction around (`-x`, `x⁻¹`). One engine and one kind of table could serve both.

What is known from the old one:

- Side conditions such as `0 <= c` go to a fact in scope, then to `positivity`.
- A failing search has to be cheap. In an ordered field it needed 2.8 GB to say no, because each step carried the whole class along.
- `mono_with(h)` added facts, and the message named the first part that has no rule.

The proved parts are in `lib/std/tactic/core/mono.hthr` and `mono_laws.hthr`, and nothing uses them. Design:
`docs/tactics/monotonicity-tactic-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/mono-failure-under-upcast-cost.md`.
