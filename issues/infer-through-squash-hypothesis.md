---
title: "`:= infer` does not use a squashed hypothesis `∥P∥` in scope to discharge `P`"
status: open
labels: [tactics,ergonomics,proofs]
area: tactics
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-06
---

Met by [[owned-erased-proof-params]]. With `h: ∥i.toNat() < xs.len()∥` in scope, `xs[i]` (`List::at(i.toNat(), h: … := infer)`) is refused:

```heather
owned fn get(xs: List<u64>, i: u64, h: ∥i.toNat() < xs.len()∥) → u64 { xs[i] }
// error: no instance for `toNat(i) < len(xs)` — the search:
//   scope: 3 binder(s) consulted, none of the goal type
//   no-rule: no evidence rule about `Nat::Lt` fits
```

The plain `h: i.toNat() < xs.len()` is found. `P` here is decidable, so `Squash::recover(h)` is a proof, and writing it by name works (`xs.at(i.toNat(), h := Squash::recover(h))`), as does the total read `xs.nth(i.toNat()).unwrap_or(0)`, which an `owned fn` reflects as a plain load under the erased bound.

## Done when
The evidence search (or omega's hypothesis collection) recovers a squashed hypothesis whose proposition is `Decide`, so `xs[i]` checks under `∥i.toNat() < xs.len()∥`.
