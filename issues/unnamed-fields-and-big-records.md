---
title: "Constructor fields without names, records with more than 64 fields, `Point(1, 2)`"
status: open
labels: [elaborator, inductives, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Three small limits on declaring data, all with one message that names no cause:

```heather
inductive Shape { Circle(Nat), Rect(Nat, Nat) }
```

    duplicate or excessive fields

1. **Two fields without names are refused.** One is fine. `Rect(w: Nat, h: Nat)` works. The old checker took `TNode(TopTree, Nat, TopTree)`. Probably each field without a name gets the same empty name, and the second is a "duplicate".
2. **A record can have 64 fields, not 65.** An x86 state, a table of opcodes or a configuration can need more.
3. **The constructor call of a record.** `Point(1, 2)` says "expected function". `Point { x: 1, y: 2 }`, `Point::mk(1, 2)` and `⟨1, 2⟩` work. The old checker took it.

## Done when

`Shape` checks, a record with 200 fields checks, `Point(1, 2)` works or its message names the spellings that do, and a field name that really is there twice is refused with that name. The check is in `crates/elab-v2-arena/src/nominal.rs`.
