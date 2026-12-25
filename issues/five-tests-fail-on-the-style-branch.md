---
title: Five tests fail on the style branch at 4ad3dceb7, and not on master
status: open
labels: [regression,library]
area: infrastructure
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

A full `scripts/test` on `claude/costs` at 0565117fb, which is `claude/style-d71c8c` at 4ad3dceb7 and the files about costs, has five failures. Each was run by itself on the unmodified 4ad3dceb7 as well, and fails there with the same message. Master at 6c936e665 passes them.

| Test | What it says | Since |
| --- | --- | --- |
| `std_facade_opaque_edits` (`crates/k1-modules/tests/project.rs`) | `SortedVec::gap_for::loop_eq`: `Fuel` | d4c03b913, "`Index(xs)` is in the library, and `SortedVec` uses it". Its parent 0475ba702 passes |
| `full_data` (`crates/k1-corpus/tests/full_data.rs`) | `Fuel` | the same commit, and its parent passes |
| `a_program_gets_its_memory_from_linux` (`crates/k1-cli/tests/objects.rs`) | `lib/std/memory/examples/primes.hthr:29:63: error: unknown field or method items on RawVec` | not looked for |
| `a_routine_for_bytes_works_on_packed_memory` (the same file) | the same error | not looked for |
| `two_proofs_in_bars_are_one` (`crates/k1-cli/tests/equality.rs`) | `there is no zero in the class Order`, at a `by positivity` | not looked for |

The first two take 5 seconds at the parent, and 20 to 40 until they stop with d4c03b913. So something about `gap_for` is far more work than before, and it isn't only just over the limit.

## Done when

The five pass on the branch.
