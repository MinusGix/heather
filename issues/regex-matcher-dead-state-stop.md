---
title: Regex matchers stop at a checked dead state
status: open
labels: [native,compiler,dsl]
area: heather-in-heather
milestone: [nh-front]
created: 2026-12-18
updated: 2026-12-18
---

The generated matchers (`name_run`, `name_scan` from `native_matcher def`) and the generic `regex_run`/`regex_scan` read every byte of their input, even after the walk has entered the automaton's dead row. On a 1 MiB buffer whose first byte is invalid, the embedded identifier matcher takes about 2.6 ms where RE2 takes 62 ns (docs/native/regex-benchmarks.md, "Starting evidence"). This is step 1 of that document's plan.

## Scope

- **Identify the dead row by its kept expression.** Each table row keeps the derivative it stands for, and `Table::check` ties the row's language to that expression (`Table::Label`, `Table::check_accepts`). So a row whose expression is the empty language cannot reach an accepting row on any suffix. No closure-set induction over the layout is needed.
- **Give every layout the same dead offset.** Transitions into a dead row go to the clamp row one past the last row. That row already exists, never accepts and loops to itself. The stop is then one comparison against a value fixed by the table's length.
- **Stop the walks.** `regex_run` and `name_run` answer 0 at the dead offset. `regex_scan` and `name_scan` answer their `best` so far, including an empty match. Prove that each stopped walk returns what the full walk returns. For the scanner, compare the `best` field, not whole states, because the byte counter differs after an early exit.
- **Keep the existing statements.** `Table::run_words`, `Table::scan_words`, `scan_longest`, `scan_accepts` and `scan_maximal` keep their statements. Keep the length premise and the encoding of 0 for failure and `k + 1` for success.

## Done when

The four routines stop at the dead offset with kernel-checked certificates and no axioms. The C tests in `crates/cli/tests/native_owned.rs` still agree with their handwritten matchers. `scripts/bench-regex` shows `first_bad` and `prefix8` at 1 MiB within 2× of their 64 B medians, and long positive inputs lose no more than 10%.
