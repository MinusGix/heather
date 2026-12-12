---
title: compile-owned: the {p}_placed certificate theorem (placement + replay) is unstaged
status: open
labels: [ownership,native,certificate,perf]
created: 2026-12-06
updated: 2026-12-12
area: heather-in-heather
milestone: [nh-ownership]
---

`compile-owned`'s certificate states `{p}_placed` as one `refl`
(crates/cli/src/owned/staged.rs): `owned_plans::placed_replayed(owned::place_program({p}_ds(), {p}_fs()), {p}_merge(), {p}_plans()) = Some({p}_q())`,
the whole program's placement, merge and the optimizer's replay at once.
Everything after it (emission, validity, layout, bytes) is staged a
routine or a part at a time ([[compile-owned-certificate-fuel]]), so this is
now the theorem that grows with the program.

Seen on a one-step SwissTable insert over record slots (two `&mut`
buffers, `List<SwissEntry>`; `swiss_find_slot`, `swiss_find_avail`,
`owned_set_ctrl_byte` as callees; 8 routines, 2161 bytes):

    the kernel rejected `swiss_i_swiss_insert1_placed`: OutOfFuel. the proof
    is right, but checks only with up to 8 times the budget

With `--no-optimize` (the plan that keeps every node) the same program
certifies and runs, so the replay is the cost. The key-array shape in
examples/owned-native/swar_table.hthr (`insert_key`, also 8 routines)
certifies with the optimizer on.

Wanted: `{p}_placed` staged like the emission. `replay` is per routine
(`replay_routines`), so the probe could read the placed and merged program
as a literal (`{p}_b()`), one theorem states placement to it, and one per
routine states that routine's replay to `{p}_r{k}()`, joined by a lemma
over `replay_routines`.

## Log

- 2026-12-12: Placement and replay are now staged per routine. At 0224e523e a single routine still exceeds the kernel budget. Run `heather compile-owned lib/native/solver/cutsat_native.hthr cutsat_solve --symbol cutsat_solve --asm /tmp/cutsat_solve.s --kernel-workers 1 --cache` with 12 GiB of address space. The 68-routine program lowers to 19412 bytes, then `cutsat_native_cutsat_solve_place_one_48` fails with OutOfFuel. Keep the imports and just this theorem and its transitive definitions from the unchecked certificate to reproduce in 312 lines. That reduced theorem also fails against the pre-fill library at 7faff8e9e. Next try separating placement and merge from replay for a single routine. Both solver exports already differed from the checked-in assembly before bulk fill, and both emit identical instructions before and after that change. Recheck and regenerate both via `scripts/linked` after fixing replay. Only cc_solve currently certifies.
