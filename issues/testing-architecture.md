---
title: Which tests to run for a change, and an alarm when merged work breaks together
status: open
labels: [testing, performance, tooling, design, lost-in-cutover, ask-minus]
area: infrastructure
created: 2026-10-23
updated: 2026-12-24
milestone: [none]
---

Minus, 2026-10-23: the tests are slower than they should be. Either Heather gets much faster, or the testing gets
smarter: quick, about the area that was changed, with an alarm when two merged changes break each other.

Today `scripts/test` runs everything, or what you name yourself. What the old setup had and today's doesn't:

- `scripts/test --pr` chose the test programs that a change can reach, from the crates and from the library
  files each test reads. For changes in the library alone that was about a fifth of the work.
  `scripts/affected-targets.mjs` still lists the old crates.
- The run of everything on master each night, with a search for the commit that broke it
  ([[sentinel-seed-follows-master]]).
- A table of how long each test took in earlier runs, so that one that became slow was noticed.
  Today each run prints times for each program, and `target/test-times.json` keeps only the last, to plan the next run.

`CLAUDE.md` says today that one full run is the rule and that a slow test shows a problem to fix, not a test to skip.
So choosing tests is for the time while you work, never for the last check before a merge.

## For Minus

Do you want the choice of affected tests back? A first step that costs little: `scripts/test --changed` runs the crates that
depend on a changed one, from `cargo metadata`, and everything when a script or `Cargo.lock` changed.

Learned before:
- A test can read a file while it runs: a document, a script, a file in `lib/`. A choice from crates alone
  misses it, so such tests need a list, or the path in the test has to be found.
- When the nightly run finds a break that the choice had left out, report that as a fault of the choice.

The text before the move to K1: `git show legacy-final-2026-12:issues/testing-architecture.md`.

## From merged issues

- [[pr-affected-runtime-readers]]: It was found by a test that compared the text of docs with a list in the code: a change to the doc alone ran no test and broke master.
- [[pr-affected-sentinel-miss-report]]: To tell such misses from ordinary breaks, the nightly run needs the list of tests that the merged change had chosen, so store it with the pull request or compute it again from the commit.
