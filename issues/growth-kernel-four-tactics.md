---
title: Four tactics exceed the recorded kernel step counts
status: open
labels: [testing,performance]
area: tactics
created: 2026-12-31
updated: 2026-12-31
---

## 🔴 ALSO FAILING ON MASTER

At `99090f71e715fc7d8db78a3b6ccf29738470d160` the clean checkout failed
`scripts/test -p heather-k1-corpus --test growth --test k1_in_k1` in the
first binary (0 passed, 1 failed). The same measurements appeared in
the C investigation. The [test](../crates/k1-corpus/tests/growth.rs)
checks the kernel work as well as the [small kernel](ring-sixteen-unknowns-growth.md).

| Case | Recorded kernel steps | Observed kernel steps |
| --- | ---: | ---: |
| rw, 16 | 2,227 | 20,476 |
| simp, 16 | 463 | 5,268 |
| ring, 8 | 11,255 | 22,495 |
| grind, 16 | 2,785 | 80,857 |

For `grind`, doubling the input takes 4.6 times the kernel steps.
That also exceeds the doubling limit. A new recording of the
[table](../crates/k1-corpus/tests/growth.tsv) alone would miss that change.

## Done when

Explain the extra work on these cases and check the doubling behavior
against the same inputs, with the original budgets available for comparison.
