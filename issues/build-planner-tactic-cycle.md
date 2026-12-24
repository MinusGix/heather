---
title: check --build-jobs / --unbuilt build nothing when a closure holds the ordered_field-linarith tactic cycle
status: closed
labels: [testing,infrastructure,memory]
area: infrastructure
created: 2026-12-18
updated: 2026-12-24
---

On master fc19428, `heather check --cache --unbuilt <file>` for any file
whose closure holds the `ordered_field` ↔ `linarith` tactic cycle
(`lib/_tests/std/algebra/ordered_field_tactic_cycle_tests.hthr`) prints only
`error: import cycle: ordered_field -> linarith -> ordered_field`, and
`heather check --cache --build-jobs 3 --build-only <same>` prints
`build: 0 modules built ahead, 0 failed` at once, with a cold store.
Elaboration itself handles the cycle; the build planner does not.

So a warm-up through `--build-jobs` builds nothing for the ownership and
native closures, and the first `heather native owned` elaborates the whole
prefix in one process. Here that stopped at the 8 GiB and then the
12 GiB memory rail (`sound_write::renv_get_set_other`), and a second run
finished by replaying what the first stored ([[native-owned-cold-images-oom]]).

Done when the planner treats the cycle as the loader does, an error in
planning is reported as one (not as zero modules built), and a test holds
`--unbuilt` to listing a closure that contains the cycle.

## Log

- 2026-12-24: Closed: this can't come up any more. Modules that import each other are refused, and there is no separate planner. crates/k1-modules/README.md; tried: import cycle: a -> b -> a. crates/k1-modules/src/schedule.rs: the library is checked by threads of one process
- 2026-12-24: Closed: this can't come up any more. Modules that import each other are refused, and there is no separate planner. crates/k1-modules/src/files.rs reports import cycle: a -> b -> a (tried); crates/k1-modules/src/schedule.rs orders the modules
