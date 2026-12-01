---
title: Close a record update's moved fields from bridges (`.. := t` or `frame`)
status: open
labels: [tactics,ergonomics,records]
area: tactics
created: 2026-12-01
updated: 2026-12-01
---

Follow-up of [[record-invariant-frame-tactic]], whose framing half landed as
record update at another instance of an indexed record
(docs/language/surface-records.md §6.2): `st with { … }` keeps every field
whose type does not mention what moved, and names one that does.

What is left is the other half the issue asked for: a field whose type *does*
mention what moved but follows from `st`'s field and one or two bridge
equations (`s1.var(k) = s.var(k)` for `k < base`, `m.moved(i, j).key(t) =
m.key(t)` for `t ≠ i, j`) still has to be written by hand. In
`WordMap::shift_skip` that is 4 of the 5 written fields, each an `omega` over
`st`'s field and one count lemma.

Wanted: a way to say "and close the remaining fields like this", e.g.
`st with { cross = …, .. := omega(cn) }` or a `frame(st, [bridges], t)` tactic
that walks the unwritten fields of the expected record, runs `t` at each with
`st.f` and the bridges in scope, and reports the fields it could not close by
name. [[grind-premise-tactic]]'s `complete(t)` is the right guard for "a field
closed by a tactic that left a hole".
