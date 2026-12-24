---
title: "An indexed type refuses a constructor with an implicit field, and doesn't say why"
status: open
labels: [types,diagnostics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

import std::core;
    inductive Up(f: ℕ → ℕ, a: ℕ): ℕ → Sort {
        itself: Up(f, a, a),
        higher({ b: ℕ }, more: Up(f, a, f(b))): Up(f, a, b),
    }

    error: unsupported constructor

The message points at the word `inductive`, not at `higher`. With `b: ℕ` without braces it works, and then every use says `higher(_, more)`, although `b` is known from the type.
`Above` in `lib/std/graph/dominator_tree.hthr` is this type.

## Done when

`Up` checks, or the message points at `{ b: ℕ }` and says that it isn't supported there.
