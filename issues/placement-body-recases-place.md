---
title: placement_body re-cases Stmt::place, so every place extension edits it
status: closed
labels: [ownership,placement,proofs]
area: heather-in-heather
created: 2026-12-01
updated: 2026-12-24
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

## Log

- 2026-12-02: The `Op` arm no longer re-cases `place`: `Stmt::place`'s `Op` calls `PEnv::op`, and `bs_place_ok` and `bs_shape_place` both take one lemma, `bs_op_binds` (`OpBinds`: the slot pushed, its id at or past `next`, the next id past it), so a change inside `PEnv::op` (here, narrow settling) is proved once. The other arms still re-case; the same shape (a per-statement `…Binds` record next to its placement helper) is the path for them.
- 2026-12-24: Closed: this can't come up any more. About how one old proof file was arranged. docs/language/ownership-k1-design.md §8, 'The old work, part by part': placement is dropped
