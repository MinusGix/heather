---
title: The self-hosted and host slot counts disagree after bool
status: open
labels: [testing,kernel]
area: heather-in-heather
created: 2026-12-29
updated: 2026-12-29
---

## 🔴 ALSO FAILING ON MASTER

At `8f47c229e31014e7cb79ef444e9b673fa21b0dc3` a clean checkout gave
0 passed and 1 failed with
`scripts/test -p heather-k1-corpus --test k1_in_k1 core_in_order`.

The comparison in [k1_in_k1.rs](../crates/k1-corpus/tests/k1_in_k1.rs)
stops at `bool`. The environment reports 259 cumulative slots, while
`host.len()` is 261. This is before the replay of the accumulated records.

## Done when

Find the first declaration with different slot accounting. Restore
agreement through `bool` and the remaining inputs, keeping the replay
comparison and the check that the emitted records contain no axioms.
