---
title: Printing a kernel term for debugging can fill the memory
status: open
labels: [kernel, diagnostics, lost-in-cutover]
area: kernel
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Printing a kernel term with `{:?}` can fill the memory. A term of the small kernel shares its parts, and `Debug for Expr` (`crates/k1/src/expr.rs`) prints each part again at every use. A term with 40 doublings (`x1 = pair(x0, x0)`, `x2 = pair(x1, x1)`, …) has about 40 nodes and prints as 2^40.

This matters when something goes wrong: `assert_eq!` on two terms in a test prints both, and so does a `dbg!`. The test then ends by running out of memory, and not with the difference. I found this by reading the code and haven't seen it happen. Messages for users don't go this way, they have their own printer (`crates/elab-v2-arena/src/read_back.rs`).

The old kernel stopped after 512 nodes and at depth 64 and wrote `…` there, after such a print had used up a machine's memory: `git show legacy-final-2026-12:crates/kernel/src/fmt.rs`. That is about 60 lines for the terms of today. It also printed them in a readable form (`λ`, `Π`, `x0`) and not as Rust data.

## Done when

`{:?}` of a term with 40 doublings gives less than a page and ends with `…`, with a test.
