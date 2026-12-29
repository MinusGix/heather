---
title: The Heather elaborator and the host disagree on the number of slots after bool
status: open
labels: [tests,elaboration,regression]
area: language
created: 2026-12-29
updated: 2026-12-29
---

On a clean checkout of master `4fba1abcadc1e057b18f0a6b6f69c85965563b97`, run

```sh
scripts/test --isolate heather-k1-corpus k1_in_k1 core_in_order
```

The reference kernel replays all 3,423 slots of `k1/entry.hthr`. Both elaborators get 90 slots for the 74 declarations of `logic`. After `bool`, `crates/k1-corpus/tests/k1_in_k1.rs:688` reports 262 slots in the second elaborator's environment and 264 in the host. All declarations have parsed and elaborated by this point. The test stops before replay of the module.

This is earlier than the failure in `option` tracked in [[core-in-order-rejects-bind-guard-some]]. Compare the two counts after each top-level declaration in `lib/std/core/bool.hthr` to find the first disagreement.

## Done when

The two elaborators agree on the cumulative slot count and the wire replay reaches the end of every module in `core_in_order`.
