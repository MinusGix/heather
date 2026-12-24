---
title: Tests inside each other cost the optimizer the square of their number
status: closed
labels: [perf,native]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Straight code cost the optimizer the same for each operation, however long it is. A row of `if x < 3 { .. } else { if x < 10 { .. } else { .. } }` didn't: twice as many tests cost up to four times as much.

| tests | all on one value | each on another value, `x ⊕ (y + 3 * k) < c` |
| --- | --- | --- |
| 4 | 1.3 million steps | 1.6 |
| 8 | 3.9 | 3.8 |
| 16 | 13.9 | 11.0 |
| 32 | 57.7 | 37.3 |

That is the whole optimizer, with all rules of the library.

All tests that are known to be false are in one class, the constant `false`, and two places went through all of them for each new one:

- `Graph::tell` told a fact to the ways to compute the class. It took them after the class had joined the constant, so it took those of every test before.
- `Graph::learn_more` looked again at the class of each user. All the older tests on a value are its users, and they are that one class.

Now `tell` takes the ways that the class had before, and constants aren't looked at again. The rows take 0.5, 1.0, 2.2 and 5.4 million steps, and 1.0, 1.8, 3.7 and 7.6. `band_tests` in `lib/native/examples/optimized.hthr` fails if it comes back.

`utf8_valid` still takes 34 million steps for its 124 operations, where `sort` takes 1.5 for 24. That isn't from this.

See [[optimizer-rules-as-theorems]].
