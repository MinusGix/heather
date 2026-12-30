---
title: A theorem about any `Compare` needs its type written out at `Nat` and at pairs
status: closed
labels: [language,classes]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-30
---

```heather
import std::finite::orders;
import std::num::nat;
theorem not_less<P: Compare>({ p, q: P }, h: p <= q): ¬(q < p) { P.not_lt_of_le(h) }

theorem numbers({ p, q: Nat }, h: p <= q): ¬(q < p) { not_less(h) }
// error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps

theorem pairs<K: Compare>({ p, q: Pair<Nat, K> }, h: p <= q): ¬(q < p) { not_less(h) }
// error: type mismatch, with the whole theorem marked and no word about what differs
```

`not_less<Nat>(h)` and `not_less<Pair<Nat, K>>(h)` check. Without the type, `P` has to be found from `p <= q`, where the order comes from `Compare<P>` while `P` isn't known.

Two things are wrong: that it fails, and that neither message says where or why.

## Done when

Both check without the type, or the message points at `not_less(h)` and says what to write.

## What was done

- `structure_from` and `resolve` in `crates/elab-v2-arena/src/instance.rs` (together with delayed-mismatch formatting via `mismatch_at`) allow `not_less(h)` to infer `P` directly at both `Nat` and `Pair<Nat, K>`.
- Removed the explicit `<ℕ × K>` workaround annotation in `lib/std/memory/table.hthr`, and added regression tests for both `Nat` and `Pair<Nat, K>` in `crates/k1-cli/tests/instances.rs`.

