---
title: Close a record update's moved fields from bridges (`.. := t` or `frame`)
status: closed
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

## Log

- 2026-12-01: Implemented as the update's rest closer `st with { f = v, .. := t }` (docs/language/surface-records.md §6.5): each unwritten field is kept as `st.f` where that converts to the field's type at the expected instance, and closed by `t` otherwise, with the old value bound under the field's name (an alias: `omega` reads it, `omega_only(f, …)` lists it). A field `t` does not close is refused by name ("`.. := …` does not close `b4`, whose type moved from `st`'s to `bn < 4`: …"); in inference position the closer is refused. The `frame(st, [bridges], t)` tactic was not built: the elaborator already decides each field where the literal checks it (§6.5 says why). `WordMap::shift_skip` now writes only `cross`; its other four written fields are `.. := omega(nj, cn, dl, before_z)`, kernel work about the hand-written version's. Probes and refusals: lib/_tests/std/core/record_update_rest_tests.hthr. Tree-sitter grammar and formatter updated. Found on the way: [[runtime-link-fuel-after-record-match-aliasing]] (stored_words fails at the integration head, blocking word_map_laws; this round's client was checked on a binary with ce6608254's crates diff reverted).
