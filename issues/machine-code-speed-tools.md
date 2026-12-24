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

- `scripts/bench-native` ran the linked functions next to Rust's, counted their instructions and compared the numbers
  with a stored record

All are gone. `scripts/perf` measures how long checking takes, and not how fast compiled code is. The numbers for the new
compiler were measured once by hand (`docs/native/compiler-design.md`, "What the optimizer should send"): `sum` takes 1.44
ticks a byte and GCC's 0.63, a search in a table 800 a call and GCC's 144.

## What should happen

- Done: `scripts/race` runs 23 programs next to GCC's and Rust's code, keeps the numbers, and names each program whose instructions
  got more or fewer ([bench](../bench/README.md)). Clang isn't in it.
- Partly done: each program's page has our machine code next to GCC's, and how often each instruction runs. `scripts/clock --why` replays a program in
  [a model of the processor](../bench/clock/README.md), and says for each instruction how long it waits and how often it is guessed wrong. `--without` says what would be won if some of them weren't there.
- The compiler is to choose by [the small model](../docs/native/processor-model-design.md), and the
  same model should explain its choice: [[optimizer-infers-from-a-processor-model]].

An exact simulator is worth it only if the first two are not enough.

`docs/native/regex-benchmarks.md` and `git-packs.md` still tell the reader to run `scripts/bench-*`, which are gone.

## What the race found

[What would help most](../bench/what-would-help.md) has ten changes in order. The issues behind it:

- for the reader, [[native-reader-one-loop-for-all-values]], [[native-reader-store-after-loop]] and [[native-reader-sums-in-tests]]
- for the optimizer, [[native-race-for-the-optimizer]]
- for machine code and object files, [[native-registers-saved-in-loops]] and [[native-tables-and-bit-counts]]
- for the language and its tactics, since the programs have theorems, [[decreases-two-calls-after-a-loop]], [[omega-cost-after-earlier-loops]], [[loop-proofs-over-words]]
  and [[fmt-for-in-parenthesis]]

Worth reusing: `git show legacy-final-2026-12:crates/linked/benches/baseline.tsv` (the record),
`legacy-final-2026-12:crates/cli/src/perf_obj.rs`, `perf_sim.rs` and
`perf_fit.rs` beside it, `docs/native/performance-models-design.md`, and the tables in
`profiles/llvm`, which are still on master.

## From merged issues

- [[owned-loop-overhead]]: A target for the byte loop that counts newlines: 7 instructions per byte (load, compare, jump, add, add, compare, jump), written as `for x in xs { if x == 10 { n := n + 1; } }`. What the old code added, and what to look for: a counter that only shows that the loop ends, a condition stored as 0 or 1 and tested again, a second bounds check, a narrowing after a load that is narrow already, a constant loaded in each round, a jump to the next instruction, and a table inside the loop.
