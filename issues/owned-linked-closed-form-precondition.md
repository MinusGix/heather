---
title: linked owned fn: prove spec_pres holds at every coded argument (closed-form precondition for safe wrappers)
status: closed
labels: [ownership,native,linking,proof]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-05
---

A linked `owned fn` (`crates/linked/generated/OWNED.tsv`,
`generated/owned.rs`) is called through a safe Rust wrapper. Its
certificate's `<p>_end_to_end` (`EndToEnd`, docs/native/owned-native-cli.md
§2) holds at arguments meeting `spec_pres` (lib/lang/ownership/spec_world.hthr):
the arguments coded at their signature, the recursion ending within
`spec_bound()`, and what the ownership check's verdict owes (`Due`) along
the meaning. That is decidable per depth but stated as the checker's
residuals, not in closed form, so nothing proves that *every* argument a
Rust caller can pass (any `&mut [u64]`, any word) meets it.

For the exports linked today (`uf_find`, `uf_union`: total reads and
writes, loops measured by `decreases`) it plausibly holds everywhere, and
`crates/linked/tests/union_find.rs` checks the code against the source
transcribed into Rust on arbitrary arrays, but the wrapper's `SAFETY`
comment names this as the one premise taken on the program's shape.

## What is wanted

- A theorem, emitted per export (or a lemma over a syntactic class of
  programs: total element access, every loop measured, no world
  statement), that `spec_pres` holds at every coded argument list, so the
  certificate's clause has no premise a Rust caller cannot meet by type.
- Then `heather_cli::linked::owned_rs` can require it (refuse an export
  whose certificate lacks it, or declare that export's wrapper `unsafe`).

## Related
- [[owned-linked-exports]]
- [[compile-owned-end-to-end-certificate]]

## Log

- 2026-12-05: Done, per export, with no axioms. `lib/lang/ownership/spec_closed.hthr` proves
  `spec_total`: a program whose functions meet `Closed` (each call reached is of
  coded, word-length arguments at a smaller `rank`; answers coded; what the
  verdict owes holds given smaller callees) meets `SpecTotal`, `spec_pres` at
  every argument list coded at the signature whose sequences' lengths fit a word
  (`Inv`), which is every argument a Rust caller's words and slices make.
  Smallness is generic (`sm_stmt`, `sm_mean` over `sc_shallow` bodies and an
  `ElemsSmall` schema); the file's rules (`wk_`, `mc_`, `od_`) discharge
  `Closed`'s obligations by walking a body.
  `lib/_tests/lang/ownership/owned_union_find_pres_tests.hthr` walks `uf_find`'s and
  `uf_union`'s programs (ranks: fuel, `n + 1`, `n + 2`), and
  `owned_union_find_tests.hthr` restates them at the published programs
  (`uf_find_pres_total`, `uf_union_pres_total`, by conversion).
  `heather compile-owned` restates a source's `<function>_pres_total` in the
  certificate (`<p>_pres_total`, kernel-checked) and writes `# precondition:
  closed` in the `.s`; `heather_cli::linked::owned_rs` writes a safe wrapper
  citing it, or a `pub unsafe fn` with a `# Safety` section where the line says
  `open`. `generated/owned.rs` no longer takes `spec_pres` on the program's shape.
