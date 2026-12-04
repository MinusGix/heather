---
title: linked owned fn: prove spec_pres holds at every coded argument (closed-form precondition for safe wrappers)
status: open
labels: [ownership,native,linking,proof]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-04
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
