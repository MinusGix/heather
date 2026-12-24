---
title: The rules for `if h: P { … }` belong in `std::core::condition`
status: open
labels: [library,language]
area: mathematics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`Condition::taken(h)` says that `if P { a } else { b }` is `a`. It doesn't fit an `if` whose branch uses the test, as `if h: i < n { s.get(i, h) } else { … }` does, and the error is only "type mismatch" or "blocked conversion".
Such an `if` is a match on the bit of the test, so a rule for it has to speak about that bit.

[lib/std/memory/lists.hthr](../lib/std/memory/lists.hthr) has rules that work:

| | |
| --- | --- |
| `Bool::if_taken(Condition::on(h), λ _ => Refl())` | it is the first branch, since `h: P` |
| `Bool::if_skipped(Condition::off(not))` | it is the second one, since `not: ¬P` |
| `Condition::if_rule(Q, λ h => …, λ past => …)` | `Q` holds for whichever it is. The second branch doesn't use the test |
| `Bool::if_both(_, _, _, Q, λ h => …, λ past => …)` | the same if both branches use it |

`Condition::if_rule` is in [std::core::loop](../lib/std/core/loop.hthr) since 2026-12-24, beside `choose_is`. The others are still there. They have nothing to do with memory, and `std::core::condition` is where one looks.

## Done when

They are next to `Condition::taken`, and the [proof guide](../docs/proof-guide.md) names them. One rule would be better than four: `rw(h)` or `simp` could take the branch.
