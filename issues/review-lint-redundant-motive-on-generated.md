---
title: --review reports a redundant motive where the measure lowering wrote one
status: closed
labels: [lint,match,diagnostics]
area: language
created: 2026-11-01
updated: 2026-12-24
---

Found by the slice-7 sweep of [[match-motive-sweep]] (2026-11-01). `heather check --review` reports "this explicit `match` motive is redundant" at five sites where no motive is written. Each site is the `decreases` clause of a measure-compiled `fn`, or a generated match inside one:

- `lib/_tests/native/runtime/rt_tests.hthr:240`
- `lib/_tests/std/tactic/omega_tests.hthr:268`, `:298`
- `lib/std/parser/parser_recursion.hthr:20`
- `lib/std/parser/parser_repetition.hthr:17`

The lint judges motives the measure lowering wrote, not motives in the source. Its fix span would delete source text that is not a motive.

## Done when
The lint fires only on motives written in the source. Measure-lowered and generated matches are excluded, and a probe pins it.

## Log

- 2026-11-05: gardener: cites a file it shares with [[omega-guard-reads-nat-match]] (`lib/_tests/std/tactic/omega_tests.hthr`).
- 2026-12-02: 2026-12-02: inferred measures ([[measure-inference]]) reach the same lowering, so `--review` now also reports this at a `fn` with no `decreases` that recurses by an inferred measure (e.g. `gcd` in `lib/_tests/std/core/measure_inference_tests.hthr`), spanned at the declaration.
- 2026-12-04: Also at the `decreases` of an `owned fn`'s `while` and of a spec function beside it (lib/_tests/lang/ownership/owned_union_find_tests.hthr, `uf_find` and `uf_root`), measure written or inferred.
- 2026-12-08: Set `generated: true` on all compiler-generated `ExprKind::Match` nodes in `measure.rs`, `measure_lex.rs`, `loops.rs`, `mutual_rec.rs`, and `function_induction.rs`, added `!self.in_generated()` to the checking-position review probes, and added written-AST verification (`has_written_match_motive`) in `run_source_lints` so synthesized matches can never report a redundant motive. Verified silent on `nat_map.hthr:72`, `parser_recursion.hthr`, `parser_repetition.hthr`, `measure_inference_tests.hthr`, `parameter_modes_tests.hthr`, and `warnings::review_redundant_motive_ignores_measure_lowered_matches`.
- 2026-12-24: Closed: merged into [[lint-roadmap]]. Its lesson, never to report generated code, is kept there.
