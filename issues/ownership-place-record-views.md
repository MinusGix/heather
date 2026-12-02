---
title: "Ownership `place`: place a view of a record as a single reference (remove C2)"
status: closed
labels: [ownership,placement,codegen]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-01
---

While proving `PlaceComplete` for ownership M1.2 (`docs/language/ownership-design.md`
§3.2), `place` (`lib/lang/ownership/placement.hthr`) was found unable to place
a view of a word or a record (`C2`), so those programs currently fall outside
the `PlaceComplete` fragment (`lib/lang/ownership/placement_seam.hthr`).

A view of a record lives at a single byte offset inside its parent block and
has a fixed layout (`LRecord`), so it can be placed as a single reference slot
(just as a whole record holder is), without needing a length slot.

## Wanted

- Extend `placement.hthr` to place a `KView` on a record as a single reference
  slot at the narrowed byte offset.
- Update `placement_stages` / `placement_sound` to cover record views (zero
  axioms) and widen `PlaceComplete`'s fragment (`placement_seam.hthr`) to
  include them, retiring restriction `C2`.

Related: [[ownership-end-to-end-slice]], [[ownership-discipline-over-code]].

## Log

- 2026-12-01: Implemented: `place` places a `View` of an `LRecord` as one reference slot at the walk's narrowed offset (`placement.hthr`); stage proof `rec_view_goal` in `placement_leaves.hthr`; fragment widened in `placement_seam.hthr` (C2 now only word views); `place_complete` covers it (`pc_slot_rec`, `pc_root_nonword_rec`); two `LRecord` arms in `placement_body.hthr`. Zero axioms on `ownership_end_to_end` and `place_complete`. Tests: `rec_views_*`, `prod_agree`, `scale_agree` in `placement_tests.hthr`.
