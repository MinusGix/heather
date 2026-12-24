---
title: A constant such as `pi` takes its type from the other operand
status: open
labels: [ergonomics,notation]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`pi<K>` is a constant of any ordered field, like `0` and `1`. A numeral takes its type from the
other operand, and a constant with a type parameter doesn't, as soon as it stands inside an
operator:

```heather
import std::analysis::functions::pi;
import std::analysis::real::field;

theorem a(x: CReal): x < pi → x < 4 { λ h => by linarith(h, pi::lt_four<CReal>) }

// error: no instance, at `2 * pi`
theorem b(x: CReal): x < 2 * pi → x < 8 { λ h => by linarith(h, pi::lt_four<CReal>) }
```

`sin(x + 2 * pi) ≈ sin(x)` and `cos(pi / 2 - x) ≈ sin(x)` fail in the same way, so the library
says `pi<K>` in these places.

Functions have the same problem, on either side of a relation:

| Statement | |
| --- | --- |
| `exp<CReal>(1) + 5 < 9` | fine |
| `sqrt<CReal>(3) < exp(1) + 5` | no instance |
| `exp<CReal>(1) < 1 + exp(1)` | no instance |
| `sqrt<CReal>(2) * sqrt(2) < 3` | no instance, though `exp<CReal>(1) * exp(1)` is fine. `sqrt` has a default argument |

A numeral inside a function, `exp(1)`, doesn't have a type of its own either, so the type in the
first operand doesn't get to it.

Wanted: where the class of an operator isn't known from its first operand, the elaborator waits
for the other one, or for what is expected, as it does for `2 * x`.

## Log

- 2026-12-24: The same with a number inside an `if`: `(if c { 1 } else { 0 }) * x` with `x: K` fails with "expected: Nat, found: K", and `x * (if c { 1 } else { 0 })` works. `1 * x` and `(1 + 1) * x` work too. The identity matrix has such sums, and `lib/std/linear/matrix.hthr` writes `(1: K)` there.
