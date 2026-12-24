---
title: Goals about fractions say `rSame(x, 2)` and `rone / Rat::of_nat(2)` for `x ≈ 2` and `1 / 2`
status: open
labels: [diagnostics,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num::rat::field;
import std::data::list::list;

theorem a(x: Rat): x ≈ 2 { ?goal }
theorem b(x: Rat): x = 1 / 2 { ?goal }
theorem c: ([]: List<Int>) = [1, 2] { ?goal }
theorem d: ([]: List<Rat>) = [1, 2] { ?goal }
theorem e: ([]: List<Rat>) = [1, 2] { Refl() }
```

| | Printed | Should be |
| --- | --- | --- |
| `a` | `rSame(x, 2)` | `x ≈ 2` |
| `b` | `x == rone / Rat::of_nat(2)` | `x = 1 / 2` |
| `c` | `Nil<Int> == [OfNat(1), OfNat(2)]` | `[] = [1, 2]` |
| `d` | `Nil<Rat> == [1, 2]` | |
| `e` | `Nil == [rone, std::num::rat::field::Rat::of_nat(2)]` | the same as `d` |

At a type like `Rat`, the fields of its class are computed away: `≈` is `rSame`, `1` is `rone`, `2` is `Rat::of_nat(2)`. For `K: CommRing` the goal shows `x ≈ 2`.
So a printer has to know which function is the `≈`, the `0`, the `1` and the `of_nat` of an instance. Some of it is there already, since `d` is right, and `<`, `<=` and `+` of `Rat` are printed as they are written.

Whoever computes with matrices of fractions sees such goals all the time.

**Done when** the table's right column is printed.

## Log

- 2026-12-24: The same for a type of the library or of a user. `theorem t<K: CommRing>(B, C: Matrix<K, 2, 2>): (B + B) * C ≈ C { ?g }` with `import std::linear;` shows `Matrix::add(B, B) * C ≈ C`. `*` is shown, since `Matrix::mul` is declared `as *`. `+` comes from `instance … AddCommMonoid<Matrix<K, m, n>> { add := Matrix::add, … }`. For `Rat` the printer has a list of names (`radd`, `rmul`, … in `print.rs`). One rule would do for all: a function that an instance gives for `add` is shown as `+`.
