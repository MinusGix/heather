---
title: A size-free Linux specification for whole programs, not only for one tree
status: open
labels: [itree,semantics,proofs]
area: heather-in-heather
milestone: [none]
created: 2026-10-21
updated: 2026-12-24
---

A specification of a Linux program says "read some bytes" without a number, and the program asks for a certain number each time. `ITree::sized(max, t)` (`lib/std/sys/os/linux/trees/core.hthr`) turns the first into the second for one tree, and `ITree::implements_sized` proves that the result implements the specification.

For whole programs this step is missing. A `Program` is a family of trees, one for each amount of fuel, and carries a proof that more fuel only extends a tree (`ITree::Below`). So one needs:

- `ITree::translate` keeps `ITree::Below` and `ITree::Same`, for any map of events. It belongs in `lib/std/codata/itree/trace.hthr`. The facts about `Below` there (`below_bind`, `iter_below`) have the same shape of proof.
- With it, `Program::sized` and `Program::implements_sized`, beside `Program::implements_of_trees`.

It is worth doing if the new compiler's theorem about `main` uses these trees. [[linux-syscall-trace-model]] owns that question.

The text before the move to K1: `git show legacy-final-2026-12:issues/linux-sized-program.md`.
