---
title: Corpus tests stop at the selective import in std::num::creal
status: open
area: language
labels: [tests,modules,regression]
created: 2026-12-29
updated: 2026-12-29
---

Both commands reproduce the failure on clean master `4fba1abcadc1e057b18f0a6b6f69c85965563b97`.

```sh
scripts/test --isolate heather-k1-corpus trait_bounds_and_syntax algebra_bounds
scripts/test --isolate heather-k1-corpus std_algebra_tactics algebra_without_axioms
```

`lib/std/num/creal.hthr` imports `std::num::nat::{ sub }`. The helper in `crates/k1-corpus/tests/support/scopes.rs:22` asserts that no import root has a selection. It panics before checking the algebra examples. It currently records visibility per module, so just dropping the assertion could introduce extra names.

## Done when

The test loader honors the selected names, including which ones are visible through a public import. Both tests finish and a negative case shows that a sibling outside the selection remains unavailable.
