---
title: Show me why my proof failed
reviewed: 2026-12-17
milestone: tac-general
---
## Done when
If I forgot to say two buffers can’t overlap, Heather can show me two ranges that do. If Heather simply ran out of ideas, it tells me where it got stuck.

## Evidence
Some arithmetic errors already come with numbers that show how a machine word overflows. Other tactics still leave you to work backwards from the last proof state.

## Remaining
Try the same approach on overlapping memory and on a missing case in a proof. Check each example against the original claim before showing it.

## Resume
Remove one disjointness premise from a passing memory proof and ask mem_frame for a concrete overlapping range. Compare with a true claim beyond the search budget. Then try a surviving constructor branch.

## Handoff
See [[tactics-differential-counterexample-diagnostics]], `crates/elab/src/counterexample.rs` and `crates/elab/tests/counterexample.rs`. Keep diagnostic search off the success path.
