---
title: The small kernel and the default limit don't finish the loop equation of SortedVec::gap_for
status: open
labels: [performance, library]
area: kernel
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

On `claude/style-d71c8c` at 4ad3dceb7 two tests fail with `Fuel`:

- `std_facade_opaque_edits` (`crates/k1-modules/tests/project.rs`): `SortedVec::gap_for::loop_eq` takes more than the 100 million steps that it gives,
- `full_data` (`crates/k1-corpus`), which replays `std/data.hthr` with the default limits.

Seen on 2026-12-25 with that commit unchanged. `SortedVec` uses `Index(xs)` since d4c03b913, and that is probably the reason, but I haven't tried the commit before it.

`loop_eq` says that a loop is its own first round, so it should be cheap. Look first with `scripts/perf why SortedVec::gap_for` for what is computed there, and give the test more steps only if it has to be so.

## Done when

Both tests pass, and the reason is written here.
