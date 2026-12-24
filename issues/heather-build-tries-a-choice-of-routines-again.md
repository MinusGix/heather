---
title: A build that finds out which functions need a routine does so again each time
status: open
labels: [native, perf, cli]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

If a program is too much for one proof, `heather build` [makes a routine of one of its functions](../docs/native/compiler-design.md#which-functions-are-routines) and tries again. To find that out, the kernel runs the compiler up to 100 million steps. For `radix_sort` in the race that is about half of the 24 seconds that the build takes, and the next build does the same again, also if only a comment has changed.

The choice could be in the cache, by the text of the program's files and the version of the compiler. It is no part of any proof, so a wrong or old one makes slow code at most.

Two more things that the choice doesn't know:

- **What a call costs.** Of two functions outside of all loops the larger one is taken. A small one with a loop of its own could be better, if it has few arguments.
- **Where a step is spent.** The size is the number of expressions in the source. The kernel's steps for each function would be better, and `--report --json` has them for those that are routines.

## Done when

The second build of `radix_sort` compiles it once, and `--report` says what a call of a routine saves and fetches.
