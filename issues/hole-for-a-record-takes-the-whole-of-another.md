---
title: A hole for a record is filled with another record because one field is the same
status: open
labels: [elaborator,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
import std::num;

record Two { a: Nat, b: Nat, c: Nat }

record Small(n: Nat) { below: n <= 9 }

record Seen(w: List<Nat>) {
    s: Two,
    at: w = [s.a, s.b, s.c],
    small: Small(s.a),
    seven: s.b = 7
}

theorem first(s: Two, h: Small(s.a)): Seen([s.a, 7, s.c]) { Seen(s = _, at = Refl(), small = h, seven = Refl()) }
// error: `Refl()` proves an equality only when both sides compute to the same value
//   goal: s.b == 7
```

`at` says what the hole is: the record `Two(s.a, 7, s.c)`. But a comparison of the hole's field `?s.a` with `s.a` sets `?s := s`, the whole record, and the other fields are never compared. The error then points at a later field and says something false.

Without the field `small`, or with 7 in the first place, it checks. So whether a proof goes through depends on which field is looked at first.

It happens in proofs about loops in machine code, where `s` is what a loop changes and most of it stays the same. There the wrong guess also cost time: 10 s of a check that takes 1.8 s with the record written out (`Sha256Blocks::enters` in `lib/x86/Thread/Programs/Sha256Blocks.hthr`).

## A general answer

If a hole has a record type and one of its fields is compared with a term, replace the hole by the record with a new hole for each field. Then `?s.a` with `s.a` sets only that field. If all fields turn out to be the fields of `s`, the result is `s` again, since records have eta.

*Way around:* write the record out and leave the holes in its fields: `s = Two(a = _, b = _, c = _)`.

## Done when

The theorem above checks.
