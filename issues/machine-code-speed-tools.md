---
title: Measure how fast compiled code is, and see why
status: open
labels: [native, perf, tooling, lost-in-cutover]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

Someone changes the compiler and asks: is the code faster now, and why? The previous toolchain had
commands for this, and they worked on GCC's object files too:

- `heather perf-obj file.o name` showed the instructions with their estimated cost, the slowest chain
  in each loop, and two files side by side, also as a web page
- `heather sim-obj` ran a function on given inputs in a model of a modern processor, with caches and
  branch prediction
- `heather perf-fit` measured the processor and corrected the model's numbers

All are gone. `scripts/perf` measures how long checking takes, and not how fast compiled code is.

## What should happen

- A script that runs the routines of `lib/native/examples` next to GCC's and Clang's, and keeps the
  numbers, so that a change for the worse is seen.
- A command, or the same script, that shows where the time goes in one routine. `llvm-mca` does much
  of this for a plain listing.
- The compiler is to choose by a model of the processor (`docs/native/compiler-design.md` §10). The
  same model should explain its choice.

An exact simulator is worth it only if the first two are not enough.

Worth reusing: `git show legacy-final-2026-12:crates/cli/src/perf_obj.rs`, `perf_sim.rs` and
`perf_fit.rs` beside it, `docs/native/performance-models-design.md`, and the tables in
`profiles/llvm`, which are still on master.

## From merged issues

- [[owned-loop-overhead]]: A target for the byte loop that counts newlines: 7 instructions per byte (load, compare, jump, add, add, compare, jump), written as `for x in xs { if x == 10 { n := n + 1; } }`. What the old code added, and what to look for: a counter that only shows that the loop ends, a condition stored as 0 or 1 and tested again, a second bounds check, a narrowing after a load that is narrow already, a constant loaded in each round, a jump to the next instruction, and a table inside the loop.
