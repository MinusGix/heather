---
title: Print floats so that reading them back gives the same float
status: open
labels: [floating-point,syntax]
area: language
created: 2026-10-26
updated: 2026-12-24
---

A float printed as a decimal and read back should be the same float. Nine
digits are enough for 32 bits and seventeen for 64 bits.

The reading half is there: `round_decimal` in `lib/std/float/literal.hthr`
rounds a decimal to any format, and is proved right. There is no printer:
nothing turns a `Float(F)` into digits.

## What is needed

- `digits(x, p)`: the first `p` significant decimal digits of `x`, rounded, with
  the exponent, and text from it. `lib/std/text/decimal.hthr` prints natural
  numbers and is a start.
- The theorem, for a format of precision `prec`: when `2^prec < 10^(p-1)`,
  reading back `digits(x, p)` to the nearest float gives `x`. The printed
  number is within half a unit in the last place of `x`.
- The two cases, nine and seventeen digits.
- A printer in hexadecimal, which is exact.

The shortest output that still reads back (Ryū, Grisu) comes after that.

Sources: `docs/surveys/coq-hardware-floats-survey.md` §5.3,
`docs/library/floating-point-design.md` §15. How decimal literals of floats are
written in a program is not part of this issue.

The text before the move to K1: `git show legacy-final-2026-12:issues/float-printer-round-trip.md`.
