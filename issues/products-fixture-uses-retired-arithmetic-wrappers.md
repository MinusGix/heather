---
title: The products and symbols fixtures use retired arithmetic wrappers
status: closed
labels: [bug,tests]
area: infrastructure
created: 2026-12-29
updated: 2026-12-29
---

On the unmodified `master` commit `2962f3826ae54482bbd15a3236407f27ba95d09c`, run

```sh
scripts/test --isolate heather-k1-cli products a_product_of_numbers_computes
scripts/test --isolate heather-k1-cli symbols parameters_have_symbols
```

Both tests fail. The checker reports eight unknown uses of `mul` and one of `add` in `crates/k1-cli/tests/products.hthr`. The first is on line 24. `crates/k1-cli/tests/symbols.hthr` uses `add` on line 30. `b46a140d1` removed the two wrappers from `lib/std/num/nat.hthr`. The same tests failed in the workspace suite based on `16c4f2d19`.

A copy of the fixture with local `fn mul(a, b: ℕ) → ℕ { a * b }` and `fn add(a, b: ℕ) → ℕ { a + b }` checked on that master, all 45 declarations. This keeps the difference in spelling exercised by rewriting and the solvers without restoring the wrappers to `std`.

All 14 declarations of a copy of the symbols fixture checked with `all(λ (x, y: ℕ) => x + y, 0, [1, 2, 3])`.

## Done when

Both tests pass. The products fixture still checks agreement between the infix operators and function applications, including the two rewrite directions.

## Log

- 2026-12-29: Both tests still fail in isolation on clean master `318cda327d7ef09b6e28eb423b968cdfd4d9985e` with the same unknown names.
- 2026-12-29: Upstream `1504e3c6f` introduced `times` and `plus` in the products fixture and used `x + y` in the symbols fixture. Both isolated tests passed on clean master `48f9dc492bef7ac1e45c6b8c46fb15901ebe7222`.
