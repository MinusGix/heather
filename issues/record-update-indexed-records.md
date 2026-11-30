---
title: "Functional record update `r with { ... }` across changed value parameters"
status: open
labels: [surface-syntax,frontend,ergonomics]
area: language
created: 2026-11-30
updated: 2026-11-30
---

`s with { f = v, ... }` ([[record-update-syntax]],
`docs/language/surface-records.md` §6.2) copies unwritten fields of `s` when
rebuilding a record of the **same** type.

In invariant-preservation proofs (e.g. `InvAt(tys, strs, h0, act, vs0, ds0, s, e, m, obj_ref)` in `lib/lang/ownership/sound_*.hthr`), every state
transition produces a record with the **same** constructor (`InvAt`) at new
index arguments (`s1, e1, m1`), where 10–15 of the ~23 fields do not mention
the changed indices at all (`act_h0`, `h_frame`, `h_kept`, `act_apart`,
`h_lent_fits`, `m_na`, `m_nd`, `obj_plain_arg`, `obj_own_whole`, `cell_plain`,
`cell_hold`). Today every transition must re-list all 23 fields by hand.

## Wanted

Allow `r with { f = v, ... }` in checking position against the same record at
different type/value parameters `Rec(p1', ..., pk')` whenever every omitted
field `g` of `r` already checks at the target's instantiated type for `g` (and
refuse with the usual field-level mismatch on any omitted field whose type
changed).

Related: [[record-update-syntax]], [[surface-records]],
[[retire-braced-record-literal]].

## Done when

In checking position at `R(x2)`, `r0 with { changed = pf }` (where `r0 : R(x1)`)
copies every omitted field of `r0` whose type in `R(x1)` converts to its type
in `R(x2)`, and rejects omitted fields whose types do not convert with a clear
diagnostic naming the field.
