---
title: Proving the same recursive call decreases runs out of fuel at 32 branches
status: open
labels: [perf,omega,decreases]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

A clean checkout of `master` at `1ab363b1e600` rejected the one case tried. The fast checker reported `omega: exhausted fuel or structural limit` at the last call. The same case failed on the Wave A branch.

Use the `elab/decreases wf recursion` generator in `crates/k1-bench/src/scale.rs` with 32 arms, import `std::word` and check the resulting file with `scripts/capped target/release/heather check --root lib`. The function returns zero when `k == 0`, tests `k == i` for each `i` from 1 to 31, and returns `i + step_down(k - 1)` on a match. The last branch returns `1 + step_down(k - 1)`.

## Done when

The checker accepts the 32-arm function without raising the limits, still rejects a call on the unchanged argument, and the generated equation checks.
