---
title: owned fn / compile-owned: nested while loop blowup and callee_of READ_FUEL cliff
status: closed
labels: [ownership,native,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-06
updated: 2026-12-06
---

Compiling the 64-bit SWAR SwissTable kernels (`lib/std/data/swiss_table.hthr`)
with `compile-owned` hit two scaling cliffs:

1. **Nested `while` loops time out in `compile-owned` (>240s).**
   When the inner SWAR bitmask scan loop (`while m != 0 { ...; m := m & (m - 1); }`)
   sat directly inside the outer triangular-probing `while` loop of
   `swiss_find_slot`, `compile-owned` timed out past 240s. Factoring the inner
   loop out into a separate `owned fn swiss_scan_group` brought full certified
   `compile-owned` of `swiss_find_slot` down to **~5 seconds**.
2. **`callee_of` hits `READ_FUEL` (`crates/elab/src/host.rs:100`) on a small 2-`&mut` caller.**
   A 20-line `owned fn` taking two `&mut` buffers (`ctrl: &mut List<u64>`,
   `slots: &mut List<SwissEntry>`) and calling two `owned fn` helpers
   (`swiss_find_slot` and `swiss_find_avail` / `owned_set_ctrl_byte`) failed
   reflector/placement with `READ_FUEL` exhausted (`3032 requests`). Splitting
   insert into two steps (`swiss_probe_insert` + `swiss_commit_insert`) worked
   around it, but real multi-helper `&mut` routines should not exhaust
   `READ_FUEL` at 20 lines.

## Done when

- A nested `while` loop mirroring `swiss_find_slot` (outer probe loop + inner
  bitmask loop over `&[u64]`) compiles and certifies via `compile-owned` in
  well under 30s without manual outlining.
- A 2-`&mut` `owned fn` calling two `owned fn` helpers reflects and places
  well within `READ_FUEL` (either by memoizing/reducing host read requests in
  `callee_of` or using `Snapshot`).

## Log

- 2026-12-06: Done.

  **The `READ_FUEL` cliff was not `callee_of`.** Reproduced with a one-step insert (two `&mut` buffers, `swiss_find_slot` + `swiss_find_avail` + `owned_set_ctrl_byte`): "evaluating the tactic ran out of fuel or nesting depth, after 3016 requests". With the host loop instrumented, the untrusted machine (`crates/run`) ran the whole reflection and reached `publish`, and it was the *reply* that was refused: the host read every published declaration under one shared `READ_BUDGET` (16384 `Expr` nodes), and `owned`'s members state the program three times (`::program`, and inside `::checked` and `::placed`) beside `::ir`. The machine's refusal then fell back to the kernel's evaluator, which replays every answer given so far and ran out of `READ_FUEL` on the way, the error the issue saw; even with more fuel it would have met the same read budget. Fixed in crates/elab/src/host.rs: each published declaration is read under its own budget (the constant is documented as the budget of *one* `Expr`; the declaration count is bounded by it too), and a refusal by the read budget (`PAST_READ_BUDGET`) is no longer replayed on the kernel's evaluator, so it says what it is. Writing `::checked`/`::placed` as source naming `::program` was tried first and does not work: a lifted loop's members (`f::run::checked`) have two qualifiers, which source cannot spell.

  Test: `examples/owned-native/swar_table.hthr`'s `insert_key` (two `&mut`, two looping callees, a variable-shift byte write) reflects, places as 8 routines, certifies and runs (`owned_swar_table_nested_loop_and_two_mut_caller`). The record-slot variant over `List<SwissEntry>` reflects and runs too but its certificate's `{p}_placed` (whole-program placement and the optimizer's replay in one `refl`) is past the kernel's budget; with `--no-optimize` it certifies. Filed as [[owned-placed-replay-certificate-fuel]].

  **Nested `while` loops: not reproducible at f2e2b40.** `swiss_find_slot` with `swiss_scan_group`'s loop written directly inside the probe loop (same SWAR scan, `tries` bound and `break`s, in a copy of the kernels section of swiss_table.hthr) compiles and certifies in ~9 s standalone and 34 s including checking the scratch file cold; the outlined original took 31 s the same way. A variant writing the outer `found` from inside the inner loop: 15 s. The original nested source was never committed, so what took >240 s cannot be compared; the regression is `swar_table.hthr`'s `find_key` (nested probe + bitmask scan over `&[u64]`), certified and run in the CLI test above (~10 s).
