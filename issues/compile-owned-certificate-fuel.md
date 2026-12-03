---
title: compile-owned: certificates of multi-routine programs run out of kernel fuel
status: closed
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
- 2026-12-03: Done: the certificate is staged (crates/cli/src/owned/staged.rs, lib/native/bytes_level/bytes_level_staged.hthr; docs/native/owned-native-cli.md §2). Each routine's emission is its own theorem at the code before it, joined from the back; a routine past `staged::PART` (24) instructions is stated a part at a time (Seq chunk, leaf chunk, branch arm, loop pass, framed moves), each part a `refl` at the literal state the parts before it left, composed by one lemma per construct (`emit_framed_seq_of`, `emit_framed_instrs_append_of`, `emit_whole_of`, `emit_by_seq_of`, `emit_instrs_append_of`, `emit_by_branch_of`, `emit_by_loop_of`, `Routine::emit_of` / `emit_by_of`). Intermediate records (a branch's test, a loop's entry, the frame's moves) are `Option::get` at their own call, so only the parts' states are literals. Validity is per routine, the layout a stretch of the label table at a time, the bytes a piece at a time. cat, untab, axpy, scale_add, fold_lower and the SHA-256 schedule all certify with no axioms (crates/cli/tests/native_owned.rs no longer has an uncertified path). The schedule's certificate: 57 part theorems for its loop routine, the costliest theorem ~220k steps (a routine's close: scope check and slot cap, linear walks), `emits_1` 71k (was 251k as one routine), `placed` 57k (whole-program placement, read once). What now bounds the programs certified is `owned fn` elaboration ([[owned-fn-long-body-elaboration-cost]]).
- 2026-12-03: After the staging: `wide16`'s sixteen reads are guarded joins now (issues/owned-nth-unwrap-or-unchecked-read.md), and planning them takes minutes (issues/owned-wide-guarded-reads-cost.md), so the CLI tests leave it out; `axpy` is refused at the plan (issues/owned-loop-nine-words-guarded-reads.md).
- 2026-12-03: wc_c (one routine of 240 nodes, a loop of seven ifs) ran out again at its closing's `ids_past(r.scope())`: Body::fresh joined a branch's arms as after_yes ++ after_no, both extending `used`, so every branch doubled the scope list (6220 entries for 221 ids). Fixed at the root in bytes_level_scope.hthr: `join_ids` keeps one copy (the no arm's ids before `used`, checked by `same_ids`), a loop's outputs extend `inside ++ used`; the scope is now 221 entries and wc_c certifies (6 min at width 8). The closing also states its spare id as a numeral (staged.rs `parts.spare`).
