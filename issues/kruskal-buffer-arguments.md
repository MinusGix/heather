---
title: The benchmark compiler refuses kruskal_lists
status: open
labels: [testing,native]
area: heather-in-heather
created: 2026-12-29
updated: 2026-12-29
---

## 🔴 ALSO FAILING ON MASTER

At `8f47c229e31014e7cb79ef444e9b673fa21b0dc3`, `scripts/test -p heather-k1-cli --test race programs_in_bench_give_the_answers_of_c` finished with 0 passed and 1 failed (2 filtered out) in a clean master worktree. With the result for kruskal rebuilt from scratch the benchmark driver says that it needs the old contents of a changed buffer or that two arguments may alias. The export is `kruskal::kruskal_lists` in [kruskal.hthr](../bench/programs/kruskal/kruskal.hthr).

Determine which buffer or call the check is rejecting and why. Preserve the C comparison and the ownership check.
