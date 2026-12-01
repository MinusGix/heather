---
title: Derived laws for the core types upstream of derive
status: closed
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

## Log

- 2026-12-01: Closed as accepted (2026-12-01): the cycle is a bootstrap dependency, not an accident of module layout. `derive`'s own text needs every one of these laws: each string literal in a generator elaborates with `decide` at `char::scalar`, so that instance must precede any generator; and `derive` compares names with `String` equality (`string_eq_dec` → `list_eq_dec`, `char_eq_dec`), which is `chars_injective`, `cons_eq`, `nil_ne_cons`, `cong_head`/`cong_tail` and `code_injective`. Of the options: splitting the protocol needs a `String`-free `tactic.hthr` and host string reads (a rewrite of the protocol); moving the laws below a module that imports `derive` would put `tactic` and `derive` into the closure of every module that compares characters or strings (52 import `char`), the opposite of small closures; and restating them by generator in a downstream module would only duplicate the hand forms the core still needs. The generators' value for these shapes is covered instead: `ext` is probed on `Char`'s exact shape (derive_tests `Code`), and `decidable_eq` now derives `Char`/`String` fields and parameterised types ([[decidable-eq-parameterized-and-text-fields]]). Rationale recorded in docs/metaprogramming/host-elaboration-interface-design.md §30.
