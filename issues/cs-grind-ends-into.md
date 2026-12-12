---
title: cs_grind loses a branch on two disjunctions in ends_into
status: open
labels: [regression,grind]
area: tactics
created: 2026-12-12
updated: 2026-12-12
---

At 174591f76 the following standalone check fails with `push_inv: Or split did not close every branch`. The first surviving goal is `r = ra`. This also stops the linked compilation of both union-find exports.

```heather
import logic;
import bool;
import nat;
import bitvec;
import solver_push_inv;

theorem ends_into(ra, rb, lo, hi, r: u64, ends: (ra = lo ∧ rb = hi) ∨ (ra = hi ∧ rb = lo), m: r = ra ∨ r = rb): r = lo ∨ r = hi {
    by cs_grind()
}
```

Save as /tmp/ufsplit.hthr and run `heather check --limits dev --review --deny-axioms -L lib/std -L lib /tmp/ufsplit.hthr`. Explicitly matching on `ends` lets the same tactic finish both cases. Restore the single tactic call in owned_union_find_tests.hthr when this example passes. Related to [[hgrind-proof-power-conjunctions-and-splits]].
