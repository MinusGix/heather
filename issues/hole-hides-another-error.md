---
title: A hole can make an error of its own
status: open
labels: [diagnostics,proofs]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A hole can make an error of its own:

```heather
struct Bound<K: OrderedRing>(f: ℕ → K) { factor: K, start: ℕ, bound: (n: ℕ) → start <= n → f(n) <= factor }
fn b<K: OrderedRing>() → Bound(λ n => K.of_nat(0)) { Bound { factor: 1, start: 0, bound: λ n le => ?rest } }
```

    error: no instance

It points at the `0` of `start: 0`. With `by linarith` for `?rest` the function checks, so nothing is wrong with the `0`. The goal at the hole isn't shown.

## What should happen

A number whose type isn't known yet waits, as it does without the hole, and the message shows the goal of `?rest`.

## Log

- 2026-12-24: the other half is done. `heather check` shows a wrong step before a hole together with the hole, and every hole of a proof
  ([[check-reports-every-error]]).
