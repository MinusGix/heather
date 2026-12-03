---
title: place_complete does not cover calls of inlined loop functions
status: open
labels: [ownership,placement,proof]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`place` inlines each call of a loop function into its caller's routine
(`Callee::Inline(at)`, placement.hthr): `at(b)` places the loop function's
routine from the call site's next id `b` (`Func::place_at`), and
`Routine::inline` splices it in as `Seq(leaf(zeros), Loop(...))`.

What is proved and what is not:

- `placement_sound` covers an inlined call (`stage_inline`,
  placement_inline_stage.hthr): the inlined region runs as the routine's
  own run would (`inline_body_runs`, placement_inline.hthr), at the depth
  `place_how` gives (`inline_lower_at`, placement_top.hthr). `PlacementSound`
  and `EndClause` are stated for entries that are not themselves loops
  (`body_jumps(...) = False`): a loop function's own slot is
  `loop_stub()`.
- `place_complete` does not cover programs that call loops: its fragment
  premise is `calls_refused(prim, fs)` (placement_seam.hthr), which counts
  a call of a loop function as refused, so the theorem says nothing about
  them. The inlined routine's checks (`Routine::inline`'s id and shape
  checks) are computed, not proved to pass.

To close: prove that `Routine::inline` succeeds on every routine
`Func::place_at` gives for a fragment loop function at any base past the
caller's ids, then widen `calls_refused` back to `prim_or_past`.
