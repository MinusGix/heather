---
title: Five small things that the text files had to write around
status: open
labels: [ergonomics,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Met on 2026-12-24 while `lib/std/text` was written anew ([style guide](../docs/library/program-and-proof-style.md#5-what-a-finished-file-reads-like)). Each is small, and each will come back in other files. The fifth was `P { a, b: 2 }`, which is [[struct-literal-field-with-its-own-name]].

| Written | What happens | What one writes |
|---|---|---|
| `fn t(x: ℕ, xs: List<ℕ>) → Bool { x ∈ xs }` | "type mismatch, expected: Bool", though `x = 3` works there | `if x ∈ xs { true } else { false }` |
| `by omega` with `h: x <= p ↔ x <= c` in scope | it doesn't look at `h` | `have low := h.mpr(small);` before it |
| `by ground(h)` with `h: a == b` for a type with `generate decidable_eq` | it opens the function behind `==`, and doesn't see `a = b` | `if same: a = b { … } else { … }` |
| `Setoid { symm: λ h w => … }` | "expected function": the implicit parameters of the field count | `symm: λ _ _ h w => …` |
| `by ground` with `even(n + 1 - 1)` and a fact about `even(n)` | it doesn't see that both are the same, since `n + 1` isn't `Succ(n)` by computing | `have same: n + 1 - 1 = n := by omega;` among the facts |

## Done when

The first column works, or the message says what to write.
