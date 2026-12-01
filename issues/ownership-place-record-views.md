---
title: "Ownership `place`: place a view of a record as a single reference (remove C2)"
status: open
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
