---
title: The cached matrix rows in lets.hthr exhaust the kernel step limit
status: open
labels: [testing,k1,performance]
area: kernel
created: 2026-12-31
updated: 2027-01-01
---

In a clean checkout of master at `1ab363b1e600165c73351bb27f336e1a42542938`,
the full `scripts/test` run failed one of the 35 tests in
[diagnostics.rs](../crates/k1-cli/tests/diagnostics.rs). The test
`a_let_is_computed_once` checks [lets.hthr](../crates/k1-cli/tests/lets.hthr).
The kernel ran out of steps on line 34.

```heather
theorem fibonacci: (power(48))(0, 0) = 7778742049 { Refl() }
```

The function `kept` binds the rows once with `let` and looks up each entry
in the table. Check whether evaluating the returned closures shares those
rows and whether a different part of the computation uses up the steps.
The diagnostic alone does not distinguish these causes.

The same checkout ran out of steps in a second test of a computed table.
In [front_door.rs](../crates/k1-cli/tests/front_door.rs), `working_examples_check`
reported both `first_found` and `closed` in
[search.hthr](../examples/compiler-sketch/search.hthr#L462). Each uses
`Refl()` on `cat_alone.table()`. This is a second way to reproduce the
step limit. A shared cause is still to be established.

## Done when

`scripts/test -p heather-k1-cli --test diagnostics a_let_is_computed_once`
checks the existing 48 rounds with the usual kernel limits. The compiler
sketch also checks in `scripts/test -p heather-k1-cli --test front_door working_examples_check`.
