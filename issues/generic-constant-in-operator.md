---
title: A constant such as `pi` takes its type from the other operand
status: open
labels: [ergonomics,notation]
area: elaborator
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

Wanted: where the class of an operator isn't known from its first operand, the elaborator waits
for the other one, or for what is expected, as it does for `2 * x`.
