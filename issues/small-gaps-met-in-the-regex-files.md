---
title: Five small things that the regex files had to write around
status: open
labels: [ergonomics,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Met on 2026-12-24 while `lib/std/text/regex` was written anew ([style guide](../docs/library/program-and-proof-style.md#5-what-a-finished-file-reads-like)). Each is small, and each will come back in other files.

| Written | What happens | What one writes |
|---|---|---|
| `P { a, b: 2 }` as the last line of a block | "expected ; or }, found `{`". `P { a: 2, b }` is fine | `P { a: a, b: 2 }` |
| `fn t(x: ℕ, xs: List<ℕ>) → Bool { x ∈ xs }` | "type mismatch, expected: Bool", though `x = 3` works there | `if x ∈ xs { true } else { false }` |
| `by omega` with `h: x <= p ↔ x <= c` in scope | it doesn't look at `h` | `have low := h.mpr(small);` before it |
| `by ground(h)` with `h: a == b` for a type with `generate decidable_eq` | it opens the function behind `==`, and doesn't see `a = b` | `if same: a = b { … } else { … }` |
| `Setoid { symm: λ h w => … }` | "expected function": the implicit parameters of the field count | `symm: λ _ _ h w => …` |

## Done when

The first column works, or the message says what to write.
