---
title: Some modules' semantic images are refused on every replay and re-elaborated
status: closed
labels: [cache, module-image, performance]
area: infrastructure
created: 2026-11-18
updated: 2026-12-24
---

Found 2026-11-18 while re-elaborating the whole library cold
(`heather check --cache --expectations --build-jobs 4 --world lib lib`, a
fresh store) for the tactic-runs-on-the-machine round
([[runtime-generator-link-cost]]). Six modules' images were written and then
refused by the decoder when the same run replayed them, so each was
elaborated again:

- `invalid module-image structure: duplicate designed access path`
  (`crates/elab/src/module_image.rs`, the `DeltaEvent::Access` check):
  `bitvec_omega_tests`, `continuous_time_tests`,
  `imperative_statements_tests`, `runtime_held_for_tests`,
  `runtime_lifted_loops_tests`.
- `invalid module-image structure: slices do not partition the delta`:
  `constructor_equation_tests`.

Not caused by that round: master's binary does the same. To reproduce, twice
over one empty store:

    heather check --limits dev --cache --cache-dir /tmp/st --expectations --world lib \
        lib/_tests/std/tactic/bitvec_omega_tests.hthr

The second run says `stored module bitvec_omega_tests is unusable … — rebuilding`
and elaborates the module again; only its kernel verdicts come from the
store.

So a warm run never replays these modules, and every importer pays their
elaboration. Either the encoder writes a delta the decoder's invariants do
not admit (an access path designed twice, which the module may legitimately
do, or the decoder's check is too strict), or elaboration really designs one
twice and the encoder should refuse to write it. The first question is
which `designed` path repeats in `bitvec_omega_tests`.

## Log

- 2026-12-01: Another trigger, found 2026-12-01 dogfooding `owned fn` loops: any prefix generator over a function whose `while`/`for` is lifted (`f#run`, which the generator also runs over) writes a module image the next run refuses with `duplicate designed access path` — even a generator that publishes nothing (`fn noop(name: String) → Tac<List<Decl>> { pure([]) }` over one `while` reading a `List<u8>`). So `lib/_tests/lang/ownership/surface_tests.hthr` and `owned_customers_tests.hthr` re-elaborate on every warm run. The repeated designation is likely the lifted loop's `f::run` / `f::run_unfold` recorded both by the family (`Family::designations`) and again where the generator's pass over `Family::methods` installs it.
- 2026-12-02: One way to reach `slices do not partition the delta`, seen while working on [[record-extends-residue]]: an `expect-error` item refused *after* it had registered declarations (a record with `extends` whose refusal ran once the flattened record and its projections were elaborated) left those bindings in the module's extension with no slice covering them; the next run refused the image. Fixed there by refusing before the first registration; the general hazard (an item that fails midway is not rolled back out of the delta, or the encoder does not refuse to write it) is still this issue's. `constructor_equation_tests` may be the same shape.
- 2026-12-24: Closed: this can't come up any more. The images that wrote what their reader refused are gone. crates/k1-store/tests/fuzz.rs, seeded_round_trips; tried on lib/std: a second run has 122 hits and no miss, so every written module is read back (crates/k1-store)
