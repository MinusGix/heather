---
title: After each change in a function, a build finds out anew which functions need a routine
status: open
labels: [native, perf, cli]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-25
---

`heather build` [makes routines](../docs/native/compiler-design.md#which-functions-are-routines) of some functions so that no proof is too large, and tries for that. What it finds out is in the cache, and holds for the same functions and the same compiler. After a change in one of them it tries again from nothing. For `json_scan` in the race that doubles the time of the build.

Mostly the old answer is still right after a small change. It could be where the search begins. But then a function that has got small stays cut out, unless something notices.

Two more things that the choice doesn't know:

- **What a call costs.** A function without a loop is never cut out of a loop, and one with a loop may be, however seldom that loop runs.
- **Where a step is spent.** The size is the number of expressions in the source. The kernel's steps for each function would be better.

## Done when

A small change in `json_scan` compiles it once, and `--report` says what a call of a routine saves and fetches.

## Log

- 2026-12-25: With kept answers and routines that are compiled by themselves, what is left of a build after an edit is mostly this. `cat` of `crates/k1-cli/tests/executables_with_files.rs`, another number in `main`,
  four cores: 10 s before `main` was too much for one proof, and 20 s since. The profile has two rounds: opening the library, reading `main` and asking for the tables twice, 4.7 s until the kernel gives up on
  `main` after 100 million steps, and then 2 s for `main` with a routine cut out.

  Two ways, and neither lets the result depend on earlier builds:

  - The second round needs no new opening of the library. A proof that stands alone already has the chosen routines in its own text (`Questions::alone`), and a question can begin with them in the same way
    (`Client::begin` keeps what all questions begin with). Then one client serves all rounds. That saves about 3 s here.
  - Giving up costs as much as the limit. An estimate from the size of the code would do for functions that are far too large.
