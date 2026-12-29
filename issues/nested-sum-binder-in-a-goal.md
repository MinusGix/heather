---
title: A nested sum in a goal prints a different inner binder than the test expects
status: closed
labels: [diagnostics,tests]
area: language
created: 2026-12-29
updated: 2026-12-29
---

On an unmodified checkout of `2962f3826ae54482bbd15a3236407f27ba95d09c`, one test fails with

```sh
scripts/test --isolate heather-k1-cli sets what_the_signs_refuse
```

The assertion at `crates/k1-cli/tests/sets.rs:59` checks the goal printed for an intentional hole. The test expects `(∑ x ∈ s, (∑ y ∈ xs, x * y))`. The diagnostic prints `(∑ x ∈ s, (∑ n ∈ xs, x * n))`. The two sums have the same meaning. The difference in the inner binder also occurs on `16c4f2d19`.

## Done when

The test and the printer agree on how to name the inner binder. Keep the coverage of nested sums and precedence, and check that the outer and inner variables remain distinct.

## Log

- 2026-12-29: The same assertion still fails on clean master `318cda327d7ef09b6e28eb423b968cdfd4d9985e` when run in isolation.
- 2026-12-29: Upstream `1504e3c6f` made `Arena::binder` record the name of a reused node when the node had no label yet. The isolated test passed on clean master `48f9dc492bef7ac1e45c6b8c46fb15901ebe7222`.
