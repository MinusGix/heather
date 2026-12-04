---
title: compile-owned: a level-2 specification of an owned fn, so the certificate's EndToEnd reaches the source
status: closed
labels: [ownership,native,certificate]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-02
updated: 2026-12-04
---
`heather compile-owned` (crates/cli/src/owned.rs, docs/native/owned-native-cli.md §2)
certifies the bytes it writes against the bytes level (`<p>_runs`,
`<p>_tracks`), and states the composed `EndToEnd` at those bytes:
`<p>_end_to_end`, by `placement_sound::spec_end_to_end` (which is
`ownership_end_to_end`), for every `ProgSpec` of the function's program under
which `place` answers `<p>_q()`. Zero axioms. What is missing is a
`ProgSpec` for an `owned fn`'s program, and three things stand in the way:

1. **A lawful schema.** `owned::schema_strs` models shapes only: a list's
   `get` is its default element and a record field's `get` ignores `set`, so
   `StrsLaws` is false at it (`owned_schema_unlawful`,
   lib/_tests/lang/ownership/placement_sound_tests.hthr). Wanted: a
   data-carrying schema of the same `TypeDesc`s (a `List<Word(w)>` for
   `DList`, a product for `DRecord`, windows), its `StrsLaws` and
   `Strs::Laid` proved for every `ds`, and `place` answering the same
   program at it (by `refl` per program, or a lemma that `place` reads only
   layouts and sharing).
2. **A pinned world.** `Prog::Pinned` asks `w(g, ds) = fns(g).denote(w, …)`
   at every `ds`. For a call-free body `denote` at any world is one; a
   loop's `Jump` makes it a fixpoint, which needs a measure that decreases
   at every `ds`, not only under the precondition.
3. **Measures and the owed residuals.** `owned` checks with no function
   measured (`meas = λ _ => False`), so `need` is `None` and `EndClause`
   (which asks `p.need(g) = Some(…)`) says nothing. The `decreases` measure
   the surface loop already proves would have to be carried into the IR as a
   `Need`, the program checked with it, and each function's `Due` (its
   `RMeasure`, `Inside`, `RLen`, … residuals) discharged under `pres`. A
   precondition of the form `pres(g, args) := d.Due(…)` works where `Due`
   reads no `RPre` (no calls).

Done when the certificate instantiates `<p>_end_to_end` at a `ProgSpec` it
builds for the function, so the statement has no hypothesis left but the
machine's, and `native_owned.rs` asserts it.

## Log
- 2026-12-03: The certificate states `<p>_end_to_end` (`ProgSpec`, `spec_end_to_end` in placement_sound.hthr) at the certified bytes, conditional on a specification; `native_owned.rs` pins it. Found the three obstructions above while trying to build a specification for the customer kernels (none of placement_sound_tests, placement_tests or owned_customers_tests discharges `prog_checked` for a concrete program either). Also found [[owned-nth-unwrap-or-unchecked-read]].
- 2026-12-03: Multi-routine programs (axpy, scale_add) are past the certificate's fuel; staging it by routine is [[compile-owned-certificate-fuel]], which this composition would build on. A program `owned::place_program` trims (placement_trim.hthr, a loop past eight words) is not `place`'s answer, so `<p>_end_to_end`'s `hplace` cannot hold for it: a trimmed program needs a refinement lemma from `place`'s program to the trimmed one before it composes.
- 2026-12-03: The certificate is now staged by routine and by part ([[compile-owned-certificate-fuel]], closed): axpy, scale_add and the looping filters certify. The composition here can build on its per-routine `emits_k` theorems.
- 2026-12-03: 2026-12-03: The trim is gone: loops are inlined into their callers' routines by `place` itself (`Callee::Inline`), so `owned::place_program` is `place`'s answer for every program whose entry is not itself a loop, and `hplace` holds by refl there. An entry that is a loop is placed behind `owned::loop_entry` (`owned::program_fns`), and `EndToEnd`/`PlacementSound` cover only entries that are not loops (`body_jumps` = False).
- 2026-12-03: Calls of loop functions sit outside `place_complete`'s fragment for now: [[place-complete-inlined-loops]].
- 2026-12-04: Closed: the certificate's `<p>_end_to_end` is unconditional. `owned_spec.hthr` gives a data-carrying schema of the same `TypeDesc`s (`spec_tys`/`spec_strs`: a `DList` of words is `Seq::words`, windows of itself; other types opaque) with `spec_laws`/`spec_laid` for every `ds`; `spec_world.hthr` gives the world (each function's body iterated to the least depth at which its recursion ends with coded answers, `spec_need`, every function measured unless one performs a world statement, `spec_quiet`: the checker refuses those in measured functions), the precondition (`spec_pres`, the checker's weakest: coded arguments, ends, and the verdict's `Due` with callees' preconditions one depth down), and `spec_checks_of` turning a decided `spec_checks_below` into `prog_checked`. `Prog::Pinned` now asks the pin only at coded arguments meeting `pres` (its one use, `check_sound`). The certificate proves `<p>_checks_spec` and `<p>_placed_spec` by refl and instantiates `owned_end_to_end`, leaving only the machine's hypotheses; `native_owned.rs` pins it. Placement at the lawful schema is by refl per program, so [[place-complete-inlined-loops]] was not needed. Left: records and lists of non-word elements are opaque in the lawful schema (a program reading them would fail `<p>_placed_spec`), and `spec_pres` is the owed residuals, not the surface `requires`.
