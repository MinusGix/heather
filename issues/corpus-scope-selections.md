---
title: Two algebra tests stop at the selected import in creal
status: open
labels: [testing,modules]
area: language
created: 2026-12-29
updated: 2026-12-29
---

## 🔴 ALSO FAILING ON MASTER

A clean checkout of `8f47c229e31014e7cb79ef444e9b673fa21b0dc3` reproduced
2 failures in two focused runs, each with 0 passed and 1 failed.

- `scripts/test -p heather-k1-corpus --test std_algebra_tactics` fails in `algebra_without_axioms`.
- `scripts/test -p heather-k1-corpus --test trait_bounds_and_syntax algebra_bounds` fails in `algebra_bounds`.

Both reach the assertion against selective imports in the corpus
[scope helper](../crates/k1-corpus/tests/support/scopes.rs). The module
[creal](../lib/std/num/creal.hthr) imports just `sub` from `std::num::nat`.

## Done when

The helper handles selection with the same visibility as the module
loader and both tests exercise their algebra claims again. Include a check
that importing a selection does not expose its unselected neighbours.
