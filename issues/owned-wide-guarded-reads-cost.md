---
title: owned fn: many guarded reads in a row blow up planning and certification; the planner spills nothing under a branch
status: open
labels: [ownership,native,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-04
---

Guarded element reads (issues/owned-nth-unwrap-or-unchecked-read.md) cost a
join each. `examples/owned-native/kernels.hthr`'s straight-line kernels pay
for many of them in a row:

- `wide16` (sixteen `xs.nth(k).unwrap_or(0)`) still plans and lowers, but
  `compile-owned --no-certify` takes about nine minutes of a release build
  (2026-12-03), nearly all of it planning, and its certificate exhausts the
  test's 8 GiB rail. It certified, in seconds, while the reads were
  unchecked (issues/compile-owned-certificate-fuel.md), and it has left
  `crates/cli/tests/native_owned.rs` for now.
- `wide24` in the same form exhausted memory while planning, before any
  certificate. It now reads under one bounds test,
  `if 24 <= xs.len() { … xs.at(k) … }`, so each read is the proven plain
  load. Its refusal changed: the planner spills nothing inside a branch's
  arm, so it runs out of registers there ("in the second arm of the branch
  on 4: … no register takes 62"), not at the frame's eight slots.

The same one-test form for `wide16` is refused for the same reason. Two
gaps, either of which brings the kernels back:

- the planner (`lib/native/bytes_level/bytes_level_plan.hthr`) spills to
  frame slots inside a branch arm as it does in straight-line code (the
  unified framed-spilling work);
- consecutive guarded reads of one sequence cost less to plan and certify:
  the planning and certificate cost grows much faster than the number of
  joins, which is worth profiling before guessing (a join's arms are a
  load and a constant).

## Done when

`wide16` certifies again (back in `crates/cli/tests/native_owned.rs`'s
exit cases), and `wide24`'s refusal is the
frame's eight slots again.

## Log

- 2026-12-03: The first gap is closed: the planner spills inside a branch's arms (the frame-spilling branch, [[bytes-level-planner-limits]]). `wide24`'s refusal is the frame's again: "its frame: it needs 10 slots (the call saves' and the frame slots'), past the 8 a routine has" (crates/cli/tests/native_owned.rs pins it). Ten slots fit the frame's imm8 opening with every callee-saved register, so raising the cap to ten (bounds only, no new instruction forms) would compile it. `wide16` is unchanged here (its cost is the guarded reads' joins).
- 2026-12-04: `wide24` now compiles: its frame (ten slots and six saves) is under the widened cap ([[bytes-level-planner-limits]]); it runs natively in crates/cli/tests/native_owned.rs.
