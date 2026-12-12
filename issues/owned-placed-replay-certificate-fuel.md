---
title: compile-owned: the {p}_placed certificate theorem (placement + replay) is unstaged
status: closed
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
- 2026-12-12: Staged the input to replay for routines over 96 instructions. `place_replay_one_of` composes each schema's placement equality with a single shared proof of `replay_routine`. The 68-routine `cutsat_solve` now certifies through `EndToEnd` at normal kernel fuel. Twelve routines split. In an isolated comparison against the pre-loop-refinement library with just the new placement lemma and compiler staging, the successful release compile took 179.5 s wall, 154.4 s user + system with warm module caches and other tests running. The 19,412 code bytes agree with the previous untrusted compiler output. The reduced routine 48 check under `--review --deny-axioms --timings` recorded 454,233 and 454,659 evaluation steps for the two placement proofs, 675,358 for replay and 684 and 246 for the two joins. A negative check replacing the intermediate routine with `loop_stub()` in the one-routine test made the kernel reject both the input and the replay. The test `owned_large_routine_shares_replay_between_schemas` exercises the split even for one routine. The original ad hoc SwissTable input is absent. See docs/native/owned-native-cli.md §2 for the remaining whole-routine walks.
- 2026-12-12: With both replay staging and loop refinement, all 22 exports passed `HEATHER_KERNEL_WORKERS=1 MALLOC_ARENA_MAX=2 scripts/linked` under the usual 8 GiB address-space limit. The run took 313.7 s wall and 462.7 s aggregate CPU. The isolated and integrated certified CutSat assembly files match byte for byte.
