---
title: compile-owned: state the composed EndToEnd in the certificate once its premises are proved
status: open
labels: [ownership,native,certificate]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-03
---

`heather compile-owned` (crates/cli/src/owned.rs, docs/native/owned-native-cli.md §2)
certifies the bytes it writes against the bytes level: `<p>_placed`
(`owned::place_program` answers `<p>_q()`), `<p>_bytes` (the literal is
`Program::lower_started`'s assembly), `<p>_runs` (`lower_started_runs`,
`StartRuns`) and `<p>_tracks` (`lower_program_tracks`,
`LowerProgramSpends`). What it does not state is the source function's
meaning at those bytes: placement_seam's `end_to_end_at` composes the
lowering's theorem with `placement_sound` and `check_sound`, but takes
`PlacementSoundAll` and `CheckSound` as premises (and the program's
`prog_of_list` instance: its callees' specifications, needs and reaches).

Wanted, once those are discharged: the certificate instantiates
`end_to_end_at` at `<p>_placed` and `<p>_lowers` for the function's own
`prog_of_list`, so `compile-owned`'s output is certified against the
`owned fn`'s source meaning, and `native_owned.rs` asserts the claim.
Until then the certificate's header says the composition is outside it.

## Log

- 2026-12-03: Multi-routine programs (axpy, scale_add) are past the certificate's fuel; staging it by routine is [[compile-owned-certificate-fuel]], which this composition would build on.
