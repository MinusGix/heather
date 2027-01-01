---
title: Proving the same recursive call decreases runs out of fuel at 32 branches
status: closed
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

## Checked on perf/100x-wave-a

When the first arithmetic guard proves the strict decrease, its certificate can be reused under every later guard. If that attempt fails, the solver discards it and tries the rest of the context. No budget changed.

All 13 tests in `scripts/test --release -p heather-k1-cli --test recursion` passed, including the generated equation of the 32-arm definition, the case where only the last guard suffices and a refusal for an unchanged argument. The 16-arm benchmark took 96,211 elaborator steps and 68,224 kernel steps, down from 316,180 and 1,349,123 in this workspace. Its wire size fell from 213,274 to 38,939 bytes. These measurements include the changes to the equation builder and the VM.
