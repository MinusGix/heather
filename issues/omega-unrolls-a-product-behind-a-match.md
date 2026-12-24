---
title: `omega` takes a product apart if a `match` stands before it
status: open
labels: [tactics,performance]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`omega` reads through the name of a definition and stops at the product that it finds there. If there is a `match` between them, it doesn't stop:

```heather
import std::num;
import std::num::facts;
inductive Box { small, big(n: ℕ) }
fn Box::room(b: Box) → ℕ { match b { small => 64, big(n) => 64 * n } }

theorem a(x, n: ℕ, h: x < (Box::big(n)).room()): x / 64 < n {
    have h: x < 64 * n := h;
    by omega
}
```

    error: omega: exhausted fuel or structural limit

The first `h` isn't needed, but it's still in the context, and that is enough. With 32 in place of 64 it checks, with 64 and 1000 it doesn't. With `n * 64` in `room` it can't be read at all.

`*` computes since 49b7a4b51. A `match` on `Box::big(n)` is reduced by `whnf_in` in `Atoms::number` (`crates/elab-v2-arena/src/omega.rs`) and in `Problem::number` (`tactics/facts.rs`), and that goes on into the product:
`64 * n` becomes `n + 63 * n`, and so on. `by_name` and `unfolded` were made against this, but they only follow names. On bd8240734, before `*` computed, the example checked, and `omega` took the first `h` for an unknown number.

It showed on 2026-12-24 in `lib/std/data/tree/bit_levels.hthr`, when the sets of numbers and the product on ℕ came together. Each had passed all tests by itself. Three places there say `by ground(h)` now, which only looks at `h`, and one in `bit_tree.hthr` says `by ground`.

## Done when

The example checks with 1000 in place of 64, and the workarounds in `bit_levels.hthr` and `bit_tree.hthr` say `by omega` again.
