---
title: Float operations round through the window, so they evaluate at binary64
status: open
labels: [floating-point,mathematics,performance]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-11
---

`Float::add`, `sub`, `mul` and `fma` do not evaluate at binary64, in either
evaluator, on any operands. `Finite::add`, `mul` and `fma`
(`lib/std/num/float/arith.hthr`) round through `Format::round_exact`, which
states the magnitude in half-units of `2^qmin` (`F.dy_h`). At binary64
`qmin` is −1074, so the value 1 is a numeral of about 1,076 bits and a value
near the top one of about 2,100, whatever the operands are. `Finite::div`
and `sqrt` go through `rat_h` and have the same shape. At binary32 the
numerals are 150 to 280 bits and the operations run, at seconds and hundreds
of megabytes when the operands are far apart ([[nat-wide-evaluation]]).

The library already has the rounding that does not do this.
`Format::round_dyadic_win(mode, d)` (`round_real.hthr`) rounds a dyadic
through a window as wide as the precision (`round_hex`, `round_scaled`) and
is proved: `round_dyadic_win_correct: RoundsTo(F, mode, d.rat(), …)`. The
hardware probes (`lib/_tests/std/num/float/hardware_tests.hthr`) call it at
binary64 and the kernel checks each in well under a tenth of a second.

## Why it is worth doing

- binary64 is the format programs use. Today no statement
  `Float::add(a, b) = c` at binary64 is checked by `refl`, so nothing
  computes there: a proof cannot fold a constant expression, a tactic that
  bounds an error by computing with endpoints cannot run, a compiler pass
  that folds `double` arithmetic has nothing to run
  ([[function-ir-pass-arithmetic-folds]]).
- It is the largest hole in [[float-conformance-vectors]]. binary64
  division, square root and every special case of the binary64 operations
  are unchecked against hardware; the probes check binary64 rounding only
  by spelling the exact result themselves.
- It does not wait for [[nat-wide-evaluation]] and that issue does not
  replace it. With wide numerals fast, building a 2,100-bit numeral to keep
  53 bits of it is still the wrong algorithm, and a kernel `refl` pays for
  it in proof terms as well as time.
- The same change removes the cost that makes a binary32 sweep take hours:
  `Dyadic::add` aligns at the lesser exponent, so the sum's mantissa is as
  wide as the operands are far apart.

## Shape

1. **Equations, not new definitions.** Keep `Finite::add` as it is (its
   proofs unfold `round_exact`) and prove, for each operation,
   `a.add(b, mode) = F.round_dyadic_win(mode, a.dyadic() + b.dyadic())`
   away from an exact zero, and the signed zero `mode.sum_zero_neg` gives at
   one. The proof is short: both sides satisfy `RoundsTo` at the same real
   (`Finite::add_correct`, `round_dyadic_win_correct`), `Format::rounds_unique`
   gives `Float::Same`, and `Same` on finite values is equality of value, so
   `Finite::ext` finishes for a nonzero result. `Same` identifies the two
   zeros, which is why the exact-zero case is split off first; a nonzero sum
   that underflows to zero needs the sign of `round_dyadic_win`'s result to
   be the sign of its argument.
2. **Make evaluation use them.** Until
   [[csimp-verified-computational-replacement]] exists the equations are
   rewrite rules and a `Float::add_fast` family the evaluator-facing code
   calls. With it they become the computational definition and every
   existing call site evaluates.
3. **Far-apart operands.** When the exponents differ by more than the
   precision plus two, replace the lesser operand by a sticky unit just below
   the window before adding. The library has round-to-odd
   (`Format::round_odd`, `project.hthr`); the lemma needed is that rounding
   the sum agrees after the lesser operand is rounded to odd at two extra
   bits.
4. **Division and square root.** A windowed quotient: shift the dividend so
   the integer quotient has the precision plus two bits, and carry "the
   remainder is not zero" as the sticky bit. `round_scaled` already rounds
   a scaled integer with a division inside for decimal literals and may be
   the function to reuse. Square root the same way with an integer root.

## Done when

- `Float::add`, `sub`, `mul`, `fma`, `div`, `sqrt` and `convert` on the host
  grid at binary64 evaluate in the kernel at about the cost they have at
  binary32 today.
- `scripts/float-conformance/gen_probes.py` states binary64 vectors through
  the operations themselves, special values included, and the
  `round_dyadic_win` spelling and the `WIDTH_LIMIT` cap are gone.
- `scripts/float-conformance/run sweep` over all of `host.tsv` finishes in
  minutes.

The specification (`RoundsTo`) does not change.
