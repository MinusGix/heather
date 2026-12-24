---
title: `omega` gives up at five subtractions, and says that the goal is not arithmetic
status: open
labels: [omega,tactics,arithmetic,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

Four different subtractions on `ℕ` are fine, and five are not:

```heather
import std::num;

theorem four(a, b, c, d, e, x: ℕ, h: (a - b) + (b - c) + (c - d) + (d - e) <= x): a <= x + e { by omega }

theorem five(a, b, c, d, e, f, x: ℕ, h: (a - b) + (b - c) + (c - d) + (d - e) + (e - f) <= x): 0 <= x { by omega }
```

```
error: omega: unsupported goal or hypothesis (expected linear Nat arithmetic)
theorem five(…): 0 <= x { by omega }
                          ^^^^^^^^
```

The goal of the second one is true without the hypothesis. All of it is linear, so the message sends one looking for
a product or a function that isn't there. Whatever the limit is (each subtraction has two cases, so five have 32),
a hypothesis that is too large should be left out as an unknown, or the message should say that there are too many
cases.

Seen in `lib/std/cost/native/adding_up.hthr`: `one_less` has `a + g <= b` in place of `g <= b - a`, only to have one
subtraction less.

## Done when

- `five` checks, or the error says that there are too many subtractions, and names them.
