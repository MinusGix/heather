---
title: `rw` with the same rule twice and an open argument makes a wrong proof
status: open
labels: [bug,tactics,rw]
area: tactics
milestone: [tac-arith]
created: 2026-12-24
updated: 2026-12-24
---

`rw` with the same rule twice, where one argument is left out, makes a proof that is then refused. The message names neither the rule nor the types:

```heather
import std::core;

struct F { at: ℕ → ℕ }

fn G(q: ℕ) → F { F { at: λ i => if i < q { i } else { i } } }

theorem g_is(q, i: ℕ): (G(q)).at(i) = i { rw(G); if low: i < q { Refl() } else { Refl() } }

theorem b(i: ℕ): (G(1)).at(i) = (G(0)).at(i) { rw(g_is(_, i), g_is(_, i)); Refl() }
```

> error: type mismatch, at the whole of `theorem b(i: ℕ): …`

It checks with `rw(g_is(1, i), g_is(0, i))`, with `rw(g_is, g_is)`, and with the rule only once. It also checks if `G(q)` isn't a structure but the function itself.

It came up in the determinant ([5-determinant.hthr](../docs/library/matrices/5-determinant.hthr)), where the rule says what row `p` of a matrix is and the argument left out says which matrix. There one searches for a while, since the error is at the theorem and not at the `rw`.

**Done when** `b` checks as it stands, or the second rule is refused at its own place with what it doesn't find.
