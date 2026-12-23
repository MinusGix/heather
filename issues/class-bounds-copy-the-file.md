---
title: A class bound copies the syntax tree of the whole file
status: open
labels: [k1,elaborator,perf]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`expand_bounds` in `crates/elab-v2-arena/src/bounds.rs` calls `to_mut` on the
syntax tree. `items` keeps the copy for all its roots, but the module system
calls it with one declaration at a time, so each `<K: Ring>` copies the file.
The time then grows with the square of the file.

400 small theorems over a class took about 3 s. In a profile, copying and
dropping `Expr` nodes was 30% of the samples, and `malloc`, `free` and `memmove`
about 44%. The elaborator and the kernel were 17%.

Imports elaborate their declarations the same way, so a file with class bounds
costs its importers too. The library is moving to class bounds
([[one-algebra-hierarchy]]), so this should come first.

Tracked in `docs/library/surface-plan.md`.
