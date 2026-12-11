---
title: cs_grind exhausts its budget on a field of a padded read after a write
status: closed
labels: [tactics,performance]
area: tactics
created: 2026-12-07
updated: 2026-12-11
---

A padded read's field after a write (`slot_at(slots.put(i, s), k).key = key`)
runs `cs_grind()` past the 10 000-request tactic budget even with the key
decided (`ne: k ≠ i` and `was: slot_at(slots, k).key = key` in scope), while
the same read without the projection (`slot_at(slots.put(i, s), k) = s`)
closes in about 2 000 requests, split included
(lib/_tests/std/tactic/seq_frame_put_tests.hthr).

Measured with `HEATHER_TACTIC_PROFILE=1` while landing Tactic Upgrade 3
(registered `(read, write)` frames in `seq_frame`): the requests are almost
all `View` / `Whnf` / `Lookup`, i.e. repeated solver traversals, not the
frame step. Likely `adt_invert` unfolding `slot_at` under the projection and
splitting the stuck `nth(put(…), k)` match before the frame law rewrites it
(the same pattern made undecided padded reads cost 18k–39k requests until
`seq_frame` began doing its own key split, `rw_eager_split`).

Fix directions: let `adt_invert` not split a `match` whose scrutinee is a
registered read of a write (`FrameRule::reads`), or let a frame law rewrite
under projections before inversion runs.

## Resolution

Resolved by the unified `hgrind` engine (E-matching + congruence closure +
registered `(read, write)` frame rules without premature `adt_invert`
unfolding). Both decided (`slot_proj_decided`) and undecided
(`slot_proj_undecided`) field projections of `slot_at(slots.put(i, s), k).key`
now close cleanly under `by cs_grind()` well within budget; regression tests
added in `lib/_tests/std/tactic/seq_frame_put_tests.hthr`.
