---
title: `let ⟨row, column⟩ := inside` for a proof in bars
status: open
labels: [elaborator,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`h.left` takes a part out of `h: ∥P ∧ Q∥`, and gives `∥P∥`. The same doesn't go for the other ways to take a pair apart:

```heather
import std::std;

theorem with_let(i, j, m, n: ℕ, inside: ∥i < m ∧ j < n∥): i < m {
    let ⟨row, column⟩ := inside;
    row
}
```

**What it should do:** `row: ∥i < m∥` and `column: ∥j < n∥`, by the rule of `h.left`. No `rcases` or `Squash::rec` in the source. For a matrix or a table this is the first line of many proofs about a place.

- Every part gets its own bars, and one that has them already doesn't get second ones.
- If the type of a later part mentions an earlier one, as in `∥∃ k, P(k)∥`, then a value would get out of the bars. That stays refused, unless the goal is itself in bars or a claim with one proof (`=` on numbers, `False`, `∥…∥`). There it is right, and `let ⟨k, h⟩ := hidden` could be read that way.
- `match inside { ⟨row, column⟩ => … }` and a pattern in `λ ⟨row, column⟩ => …` go the same way.
- **To build one:** `⟨row, column⟩ : ∥P ∧ Q∥` from `row: ∥P∥` and `column: ∥Q∥`, without `Squash::mk`.

The code for `h.left` is `field_in_bars` in `crates/elab-v2-arena/src/bars.rs`. No hurry.
