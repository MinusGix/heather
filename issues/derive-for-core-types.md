---
title: Derived laws for the core types upstream of derive
status: open
labels: [stdlib,proofs,ergonomics]
area: tactics
created: 2026-12-01
updated: 2026-12-01
---

`derive`'s generators (`congruences`, `injections`, `disjointness`, `ext`,
`decidable_eq`, `decidable`) cannot run in the modules that most want them:
`lib/std/tactic/derive.hthr` imports `tactic`, which imports `list`, `char`
and `string`, so those modules (and everything below them: `logic`, `bool`,
`nat`, `option`) cannot `import derive` without a cycle. Their laws stay
hand-written: `char::code_injective`/`cong_code`, the `Decide<scalar(code)>`
instance, `string::chars_injective`/`cong_chars`, `List::cons_inj`,
`nil_ne_cons`/`cons_ne_nil`, `cong_head`/`cong_tail`, `Option::some_inj`.

Options to cost:

- **Split the protocol's data from its text helpers**: `tactic.hthr`'s
  `Expr`/`Decl`/`Tac` need `String` (names, messages) and `List`, so a
  generator module below `string` is not possible as is; a `String`-free
  core protocol would be a large refactor.
- **Generate where the type is re-exported**: run the generators in a
  module above `derive` and move clients over, leaving the core modules'
  own few uses hand-written.
- **Accept**: the core set is small and stable.

The generated forms are probed in `lib/_tests/std/tactic/derive_tests.hthr`
and `decidable_tests.hthr`, `Code`/`ext` there being `Char`'s exact shape.
