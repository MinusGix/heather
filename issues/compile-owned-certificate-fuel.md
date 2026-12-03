---
title: compile-owned: certificates of multi-routine programs run out of kernel fuel
status: open
labels: [ownership,native,certificate,perf]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`heather compile-owned` (crates/cli/src/owned.rs, `Defs::certificate`)
certifies a program with `refl` theorems that run the whole bytes-level
pipeline in the kernel: `<p>_lowered` (`Program::lower_started`),
`<p>_lowers` (`Program::lower`) and `<p>_bytes` (`assemble` of the
lowered program). That fits single-routine kernels and small loops
(`ident_end`, `w_sum`, `sum_down`, `axpy_at`, `field_width`), but
`axpy` (eight words and its loop, two routines) and `scale_add` (three
`owned fn`s and their loops, five routines) run out of fuel on all three
theorems, even at the refusal's eight-times budget:

    the kernel rejected `kernels_scale_add_lowered`: OutOfFuel. the proof is
    right, but checks only with up to 8 times the budget

Both compile and run correctly with `--no-certify`
(crates/cli/tests/native_owned.rs runs them that way, `UNCERTIFIED`).

Wanted: a certificate whose cost scales by routine. `Program::lower`
emits routine by routine (`emit_routines` / `emit_routines_guarded`
fold over `p.routines`), so the certificate can state each routine's
emitted code as its own `refl` stage theorem (the routine's code at its
label, given the program-wide tables `routine_rooms`, `program_guards`,
the placement), a lemma composes the stages into `p.lower(ps) =
Some(prog)`, and `<p>_bytes` likewise assembles per routine and
concatenates. Then drop `UNCERTIFIED` from the CLI test.

## Log

- 2026-12-03: - 2026-12-03: The Linux I/O filters (examples/owned-native/filters.hthr): `echo_once` certifies; `cat` and `untab` (two routines, ~460–550 bytes) run out at `<p>_lowered` too, even with the placement and plan given as literals (`<p>_ps()` a literal `List<Place>`), so the lowering itself is past the budget; built `--no-certify` in native_owned.rs, and io_tests.hthr states `cat_runs` but not `cat_lowers`.
- 2026-12-03: `<p>_ps()` is now always a literal: the probe reads the plan as numbers (`oc_places`) and the certificate writes it out (`places_literal`, crates/cli/src/owned.rs). Without that, a program whose plan needs the spill rung (frame slots, [[bytes-level-planner-limits]]) re-ran the planner's whole ladder in the kernel, about 2M steps a rung for `wide16`. `wide16` now certifies. That helps only the plan's cost; this issue's lowering cost stands.
- 2026-12-03: `wide16` no longer certifies within the test's memory rail: its sixteen
  reads are guarded joins now (issues/owned-nth-unwrap-or-unchecked-read.md,
  issues/owned-wide-guarded-reads-cost.md), and it is built `--no-certify`.
