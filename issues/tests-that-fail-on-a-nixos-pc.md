---
title: Four tests fail on a NixOS PC with 16 cores
status: open
labels: [tests,tooling]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Four tests fail on a NixOS PC with 16 cores, on every branch, and pass on GitHub's runner. So a full suite there is never green, and one has to know which failures don't count.

| Test | Why |
|---|---|
| `native_reads_back` and `x86_reads_back` in `crates/k1-modules/tests/read_back.rs` | "a thread for deep terms: Resource temporarily unavailable". Each core gets a thread with a large stack, and `scripts/test` caps address space at 12 GiB (`ulimit -v 12582912`). With 48 GiB both pass, in 7 seconds and with 2 GiB of real memory |
| `programs_in_bench_give_the_answers_of_c` in `crates/k1-cli/tests/race.rs` | `ld: cannot find -lc`. It links with `-static`, and NixOS has no static C library unless one asks for it |
| `a_c_program_links_and_calls_proved_code` in `crates/k1-cli/tests/objects.rs` | the same |

## What to do

- **Threads:** `crates/k1/src/nesting.rs` reserves the stacks. Either as many threads at once as fit under the cap, or a cap in `scripts/test` that grows with the number of cores. The cap is there against a
  test that runs away with real memory, and reserved stacks aren't that.
- **C library:** a test that finds no static `libc` says so by name and counts as not run, as those for arm64 do, or `shell.nix` brings `glibc.static`.

## Done when

`scripts/test` on such a PC ends without a failure, and says which tests it left out and why.
