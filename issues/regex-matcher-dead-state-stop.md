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

## Log

- 2026-12-18: Landed on branch `claude/epic-darwin-1k89i2`. The proof route is simpler than the issue proposed: it needs no expression, only a *sink* row (it rejects and every column leads back to it, `Table::sink`). `Table::sink_step` shows that a byte leaves the walk at the sink's offset. `List::for_in_stop` proves, for any `for` with `break` (`List::for_in` over `List::stop_step`), that the stopped walk ends where the whole fold ends, through any projection that stops changing. `Regex::scan_stays` gives the scanner's answer. The generator emits `if o == D { break; }` with `name::dead`, `name::sink`, `name::stay` and `name::rejects`, and `name::code` / `name::scan_code` keep their statements. `hex`, `ident` and `word` certify with `EndToEnd`. On a Xeon VM: `first_bad` went from 2.25 ms to 1.7 ns at 1 MiB, and `prefix8` from 2.44 ms to 34 ns at 1 MiB (flat from 64 B). Long positives lose 5% at 1 MiB; 64 B inputs lose 13%, and a stop on the last byte of 16 costs 20 ns more. The full table is in docs/native/regex-benchmarks.md step 2. Still open: a generic `regex_run`/`regex_scan` with a stop offset parameter, and a theorem bounding the bytes visited. Note: on master, a fresh elaboration of a module whose first declaration is an `owned fn` with a `for` fails ("the type of this `for`'s list could not be recovered") unless an earlier declaration mentions `List`. `native.hthr` and `matcher.hthr` were verified with a temporary shim declaration, which is not committed.
