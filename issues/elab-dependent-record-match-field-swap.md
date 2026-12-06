---
title: elab: matching a dependent multi-field record swaps field types in kernel check
status: open
labels: [elab,records,matching,bug]
area: language
created: 2026-12-06
updated: 2026-12-06
---

While verifying `lib/std/data/slot_map.hthr`, matching a 4-field dependent
record directly in a theorem body caused the elaborator to produce an ill-typed
kernel term (swapping field 1 `entries: List<SlotEntry<V>>` with field 2
`free: List<Nat>`) and internal context-check errors.

## Minimal repro shape

```heather
record SlotMap<V> {
    entries: List<SlotEntry<V>>,
    free: List<Nat>,
    count: Nat,
    valid: ∥SlotMapValid(entries, free, count)∥,
}

theorem SlotMap::len_alloc<V>(s: SlotMap<V>, v: V): s.alloc(v).fst.len() = s.len() + 1 {
    match s {
        SlotMap(_, free, _, _) => match free {
            Nil => refl,
            Cons(_, _) => refl,
        },
    }
}
```

Observed failures when `SlotMap::alloc` destructured `s` and the theorem
matched `s` directly with `match s { SlotMap(entries, free, count, valid) => ... }`:
1. `error: the kernel rejected SlotMap::len_alloc: NotConvertible. no checking site recorded this refusal: the kernel refused x, which has type List<Nat>, where List<SlotEntry<V>> is expected`
2. `error: internal: a named value's context does not check on its own` (on `SlotMap::not_has_alloc_before` and `SlotMap::alloc_nth_other` matching `SlotMap(entries, free, _, valid)`).

Workaround currently in `lib/std/data/slot_map.hthr`: pass the projected fields
explicitly to a plain helper `slot_alloc_go(s.entries, s.free, s.count, s.valid, v)`.

## Done when

- Matching a 4-field dependent record with `match s { R(a, b, c, d) => ... }`
  (including unused `_` binders and nested `match` on field 2) preserves field
  binder ordering and produces kernel-accepted terms.
- Add a regression test in `lib/_tests/` covering a dependent 4-field record
  whose 4th field depends on fields 1–3.
