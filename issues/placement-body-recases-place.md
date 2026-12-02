---
title: placement_body re-cases Stmt::place, so every place extension edits it
status: open
labels: [ownership,placement,proofs]
area: heather-in-heather
created: 2026-12-01
updated: 2026-12-01
milestone: [nh-ownership]
---

`placement_body.hthr`'s `PlaceOk` and `ArgShape` lemmas (the `bs_*` lemmas
over `Stmt::place`) re-derive `place`'s case tree arm by arm, with
`absurd(g)` at every arm `place` refuses. So every widening of `place`
(here: a view of a record, `issues/ownership-place-record-views.md`)
breaks them with no change to what they say: the record-view round had to
replace two `LRecord(_) => absurd(g)` arms in a file other sessions were
editing.

## Wanted

State what `place` binds per statement once (e.g. a `Stmt::place_binds`
spec or a small "an `SOut` pushes slots over ids below `next`" lemma per
leaf stage, next to the stage in `placement_leaves.hthr`), and have
`PlaceOk`/`ArgShape` consume the stages' own lemmas instead of re-casing
`place`, so a new arm in `place` is proved in one place.
