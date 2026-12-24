---
title: Tests inside each other cost the optimizer the square of their number
status: open
labels: [perf,native]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Straight code costs the optimizer the same for each operation, however long it is. A row of `if x < 3 { .. } else { if x < 10 { .. } else { .. } }` doesn't: twice as many tests cost up to four times as much.

| tests | all on one value | each on another value, `x ⊕ (y + 3 * k) < c` |
| --- | --- | --- |
| 4 | 1.3 million steps | 1.6 |
| 8 | 3.9 | 3.8 |
| 16 | 13.9 | 11.0 |
| 32 | 57.7 | 37.3 |

That is the whole optimizer, with all rules of the library. `character_width`, with 21 operations, takes 10 million steps, where `sort` takes 2.2. A function may take 100 million together with the machine code, so this is what stops a function with
many cases first, such as `utf8_valid` of the race.

Section 9 of [the design](../docs/native/compiler-design.md) says that each new fact about a value looks at all its users again. That can't be the whole reason, since the second column has a new value in each test.

See [[optimizer-rules-as-theorems]].
