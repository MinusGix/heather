---
title: Use + - * < <= ≈ and prefix - with any class
status: open
labels: [k1,classes,ergonomics]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

Today `x + y` works on `Nat`, on `Rat`, and on carriers with one of the
`Algebra` classes, whose names are listed in
`crates/elab-v2-arena/src/tactics/algebra.rs`. `designation + := C::add;` gives
an operator to one class for the whole program. A class the library declares
itself can't have `-`, a prefix `-`, or `0 < e`, and `≈` needs a function named
`Same` in scope. So `lib/std/analysis` writes `o.add(x, o.inv(y))` and
`eq(…)` throughout.

A class should say which method each operator means, and `x + y` should take the
class from the type of `x`.

- [ ] Several classes can declare the same operator.
- [ ] `+ - * / % < <= > >= ≈`, prefix `-`, and the numerals `0` and `1`.
- [ ] No list of class names in the elaborator, and no special case for `Rat`.
- [ ] Goals print with the same operators.

Tracked in `docs/library/surface-plan.md`.
