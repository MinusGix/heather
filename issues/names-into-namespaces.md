---
title: Move names that belong to a type into its namespace
status: open
labels: [stdlib,names]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

About 10,400 of 15,500 functions and theorems in `lib/std` have no namespace.
Many belong to one: `calculus_recip_error`, `rle_trans`, `analysis_mul_sub`.
The `Type_name` spelling is nearly gone. About 30 are left, such as `Has_all`
and `Within_depth`.

This needs reading, a file at a time. [[library-browser]] is for marking the
ones that look wrong, and the `rename` example of `heather-syntax-v2` moves
them. `camelCase` names (about 450 in `lib/std`) are still to be decided.

Tracked in `docs/library/surface-plan.md`.
