---
title: The sixteen-unknown ring proof exceeds its small kernel budget
status: open
labels: [testing,performance]
area: tactics
created: 2026-12-29
updated: 2026-12-29
---

## 🔴 ALSO FAILING ON MASTER

At `8f47c229e31014e7cb79ef444e9b673fa21b0dc3` a clean checkout gave
0 passed and 1 failed with `scripts/test -p heather-k1-corpus --test growth`.

The [growth test](../crates/k1-corpus/tests/growth.rs) reports
`ring, many unknowns, 16` rising from 530,250 to 657,988 small kernel
steps. The case is described in [[ring-certificate-kernel-cost]].

## Done when

Locate the additional work in conversion or in the proof the tactic
produces. Keep the sixteen-unknown input and check the series including
the smaller inputs and both kernels. Explain the cost before considering
any change to the budget.
