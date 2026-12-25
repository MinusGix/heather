---
title: `omega` reads the proofs inside of a term, for each goal again
status: open
labels: [performance,tactics]
area: tactics
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

`xs[j]` has the proof of `j < len(xs)` in it, as an argument. So an assumption such as `a[j] < a[hi - 1]` is as large as the proofs in it, and `omega` goes through all of it for each goal: it shifts the term to its place, opens names in it, and compares it with the terms that it has seen. None of that needs the proofs.

In `partition` of [quicksort](../bench/programs/quicksort/quicksort.hthr), in the arm of `if x < pivot`, that was 38 of the 50 ms of each `omega` call (2026-12-25, times printed around `p.read(…)` in `with_assumptions`, `crates/elab-v2-arena/src/tactics/facts.rs`). A single assumption took 30 ms of it, and all other twelve together the rest.

The search for what a loop keeps asks many questions in the same place, and there `omega` now reads the assumptions only once (`read_before`). Behind a loop it was much worse, 5 to 7 *seconds* for a call, since the result of the loop is the whole loop as a term. There a variable stands for it now (`with_after` in `kept.rs`), but only in a function where a loop keeps something.

## What could be done

- Before `omega` reads anything, put a variable in the place of each proof inside of a term. Two calls of `at` with different proofs would then have to become the same unknown, which they aren't today either.
- Read the assumptions once for all goals in one place, as the search does. That changes the order of the unknowns, and so the order of the numbers in messages.
- Let a variable stand for the result of every loop, and not only of one that keeps something.

## Done when

`scripts/perf why partition bench/programs/quicksort/quicksort.hthr` shows no `omega` call above 15 ms.
