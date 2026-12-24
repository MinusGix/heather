---
title: Float operations round through the window, so they evaluate at binary64
status: closed
labels: [floating-point,mathematics,performance]
area: mathematics
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-24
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

## Shape: one rounding function, by shifts

Decided in direction (Minus): improve the algorithm itself and do not wait
for [[csimp-verified-computational-replacement]]. Two reasons it is not a
`csimp` case:

- `csimp` leaves the kernel untouched by design, so `refl` at binary64, the
  probes, and anything proved by evaluation would stay as they are.
- `csimp` is for a definition that is the specification (`List::rev`,
  `Nat::pow`), where the slow form has to stay for proofs. Here the
  specification is the relation `RoundsTo`. `round_h` is one implementation
  proved against it and has no claim to be the definition; a second
  implementation beside it would be two to maintain and an equation.

What is there today is three routes to one answer: `round_h` in half-units
of `2^qmin` (a search over the format's binades); `round_scaled`, which
places a window by an estimated logarithm, divides, and falls back to
`round_rat` when the estimate is off; and `round_rat`. `window.hthr` (634
lines) exists to make the first route usable through the second.

The proposal is the algorithm every software float uses:

1. **What is rounded.** A sign, a mantissa `m`, an exponent `e` and a sticky
   bit: the magnitude is `m · 2^e` exactly, or strictly between that and
   `(m + 1) · 2^e` when sticky. Every operation produces one of these.
   - add, sub, mul, fma, convert: exact, except that an addend more than the
     precision plus three places below the other becomes the sticky bit.
   - div, `round_rat`, decimal literals: one integer division at a scale
     taken from the operands' bit lengths so that the quotient has the
     precision plus two bits; sticky is "the remainder is not zero". No
     estimate and no fallback: the scale only has to be large enough.
   - sqrt: an integer root at such a scale; sticky likewise.
2. **One function rounds it.** The result's last place is
   `q = max(e + width(m) − prec, qmin)`. Shift `m` to it; the bit shifted
   out last is the round bit, the rest join the sticky bit; increment by
   mode, sign, round, sticky and parity. In the IEEE encoding the increment
   carries into the next binade and into infinity by itself.
3. **One theorem.** If the triple brackets `x` as in 1 and has the precision
   plus two bits whenever it is sticky, the function's result satisfies
   `RoundsTo` at `x`. Each operation's correctness is then "its triple
   brackets the exact result", and `round_exact_correct`,
   `round_rat_correct`, `round_scaled_correct` and `round_dyadic_win_correct`
   become corollaries. Whether this is proved directly against
   `Finite::Below`, `Above` and `NearestEven`, or by showing the shifted
   mantissa is `Approx` in the window `F.window(q − qmin, 1)` and reusing
   `window_rounds`, is the first thing to try: the second keeps `round_h`
   and `window.hthr` as proof scaffolding that nothing evaluates, and the
   first lets both go.
4. **The function also knows inexact and tiny**, which is what
   [[float-exception-flags]] needs; returning them costs nothing.

### Prototype (untrusted, no proofs)

On bit patterns and `Nat` only, with exponents offset so that they are
natural numbers, generic in the fraction and exponent widths:

```
// Prototype: one rounding core on (sign, mantissa, exponent, sticky), by shifts.
import logic;
import bool;
import nat;
import list;

fn p2(k: Nat) → Nat { Nat::pow_sq(2, k) }
fn low(n, k: Nat) → Nat { (if n.shr(k).same(0) { n } else { n - n.shr(k) * p2(k) }: Nat) }
fn odd(n: Nat) → Bool { !low(n, 1).same(0) }
fn nz(n: Nat) → Bool { !n.same(0) }
fn lt(a, b: Nat) → Bool { !b.leb(a) }
fn mx(a, b: Nat) → Nat { (if a.leb(b) { b } else { a }: Nat) }

// Exponents are offset by K: (m, e) is m * 2^(e - K) least subnormals.
fn kk() → Nat { 8192 }

// mode: 0 nearest even, 1 toward negative, 2 toward positive, 3 toward zero.
fn away(mode: Nat, neg, rnd, st, isodd: Bool) → Bool {
    (if mode.same(0) { rnd && (st || isodd) }
     else { (if mode.same(1) { neg && (rnd || st) } else { (if mode.same(2) { !neg && (rnd || st) } else { False }: Bool) }: Bool) }: Bool)
}

fn over(f, ex, mode: Nat, neg: Bool) → Nat {
    let inf = (p2(ex) - 1) * p2(f);
    (if mode.same(0) { inf } else { (if mode.same(1) { (if neg { inf } else { inf - 1 }: Nat) }
        else { (if mode.same(2) { (if neg { inf - 1 } else { inf }: Nat) } else { inf - 1 }: Nat) }: Nat) }: Nat)
}

fn core_nz(f, ex, mode: Nat, neg: Bool, m, e: Nat, sticky: Bool) → Nat {
    let w = m.width();
    let q = mx((e + w) - (f + 1), kk());
    let s = q - e;
    let keep = (if q.leb(e) { m * p2(e - q) } else { m.shr(s) }: Nat);
    let rnd = (if q.leb(e) { False } else { odd(m.shr(s - 1)) }: Bool);
    let st = (if q.leb(e) { sticky } else { nz(low(m, s - 1)) || sticky }: Bool);
    let bits = (q - kk()) * p2(f) + keep + (if away(mode, neg, rnd, st, odd(keep)) { 1 } else { 0 }: Nat);
    (if ((p2(ex) - 1) * p2(f)).leb(bits) { over(f, ex, mode, neg) } else { bits }: Nat)
}

// The magnitude's bit pattern (no sign bit) of m * 2^(e - K) least subnormals, plus sticky, rounded.
fn core(f, ex, mode: Nat, neg: Bool, m, e: Nat, sticky: Bool) → Nat {
    (if m.same(0) { 0 } else { core_nz(f, ex, mode, neg, m, e, sticky) }: Nat)
}

fn signed(f, ex: Nat, neg: Bool, mag: Nat) → Nat { (if neg { mag + p2(f + ex) } else { mag }: Nat) }
fn sgn(f, ex, w: Nat) → Bool { nz(w.shr(f + ex)) }
fn expo(f, ex, w: Nat) → Nat { low(w.shr(f), ex) }
fn mant(f, ex, w: Nat) → Nat { (if expo(f, ex, w).same(0) { low(w, f) } else { low(w, f) + p2(f) }: Nat) }
fn pos(f, ex, w: Nat) → Nat { (if expo(f, ex, w).same(0) { kk() } else { kk() + expo(f, ex, w) - 1 }: Nat) }

fn mul(f, ex, mode, a, b: Nat) → Nat {
    let neg = !sgn(f, ex, a).same(sgn(f, ex, b));
    let m = mant(f, ex, a) * mant(f, ex, b);
    // 2^qmin squared, against one 2^qmin: qmin = -(2^(ex-1) - 2 + f).
    let e = (pos(f, ex, a) + pos(f, ex, b)) - kk() - (p2(ex - 1) - 2 + f);
    signed(f, ex, neg, core(f, ex, mode, neg, m, e, False))
}

// Magnitudes (mh, eh) and (ml, el) with el <= eh, the first the larger in the far case.
fn sum_mag(f, ex, mode: Nat, neg, sub: Bool, mh, eh, ml, el: Nat) → Nat {
    let gap = eh - el;
    (if ml.same(0) { (if mh.same(0) && sub { signed(f, ex, mode.same(1), 0) } else { signed(f, ex, neg, core(f, ex, mode, neg, mh, eh, False)) }: Nat) }
     else { (if (f + 4).leb(gap) {
        // far apart: the lesser operand is a sticky bit under three guard bits
        signed(f, ex, neg, core(f, ex, mode, neg, (if sub { mh * 8 - 1 } else { mh * 8 }: Nat), eh - 3, True))
     } else {
        let big = mh * p2(gap);
        (if sub {
            (if big.same(ml) { signed(f, ex, mode.same(1), 0) }
             else { (if ml.leb(big) { signed(f, ex, neg, core(f, ex, mode, neg, big - ml, el, False)) }
                    else { signed(f, ex, !neg, core(f, ex, mode, !neg, ml - big, el, False)) }: Nat) }: Nat)
        } else { signed(f, ex, neg, core(f, ex, mode, neg, big + ml, el, False)) }: Nat)
     }: Nat) }: Nat)
}

// a + b, the sign of b flipped first when `negate` (a - b).
fn add(f, ex, mode: Nat, negate: Bool, a, b: Nat) → Nat {
    let na = sgn(f, ex, a);
    let nb = !sgn(f, ex, b).same(negate);
    let sub = !na.same(nb);
    (if pos(f, ex, b).leb(pos(f, ex, a)) { sum_mag(f, ex, mode, na, sub, mant(f, ex, a), pos(f, ex, a), mant(f, ex, b), pos(f, ex, b)) }
     else { sum_mag(f, ex, mode, nb, sub, mant(f, ex, b), pos(f, ex, b), mant(f, ex, a), pos(f, ex, a)) }: Nat)
}
```

The whole file is here so that the run can be repeated: a vector is
`add(52, 11, mode, False, a, b).same(expected)` on the bit patterns as
numbers, evaluated a thousand to a file with `heather eval`.

Against the processor's results (`scripts/float-conformance/host_vectors.c`,
every add, sub and mul with finite operands, both formats, four modes:
40,344 vectors):

- all 40,344 agree, binary64 as well as binary32, subnormals, signed zeros
  and overflow included;
- the whole run is 27 seconds, and the file traced ran wholly in the fast
  evaluator: no number passes 128 bits, so nothing is handed to the kernel's
  evaluator. The library's operations need seconds and hundreds of megabytes
  for one binary32 sum of operands far apart, and do not run at binary64;
- as kernel theorems by `refl`, 400 of the binary64 ones check at up to a
  tenth of a second each, and a result one unit off is refused
  (`NotConvertible`).

## Order

1. The function over `Finite(F)` (not bit patterns) and its theorem.
2. `Finite::add`, `mul`, `fma`, `convert` re-pointed; their `_correct`
   theorems re-proved from the one theorem. `round_exact` has 22 uses in 3
   files, `round_h` 26 in 5; clients that use `RoundsTo` and
   `rounds_unique` do not move.
3. Division, square root, `round_rat`, literals.
4. Delete what is then unused: `dy_h`, `rat_h`, the estimate and fallback of
   `round_scaled`, and `window.hthr` if route 3's direct proof was taken.
   `round_dyadic_win` (107 uses in the real-number interval code) becomes a
   name for the new function on a dyadic.

## Done when

- `Float::add`, `sub`, `mul`, `fma`, `div`, `sqrt` and `convert` on the host
  grid at binary64 evaluate in milliseconds each and check by `refl`, as
  the prototype's do.
- `scripts/float-conformance/gen_probes.py` states binary64 vectors through
  the operations themselves, special values included, and the
  `round_dyadic_win` spelling and the `WIDTH_LIMIT` cap are gone.
- `scripts/float-conformance/run sweep` over all of `host.tsv` finishes in
  minutes.

The specification (`RoundsTo`) does not change.

## Log

- 2026-12-11: Minus: improve the algorithm fundamentally; `csimp` is separate work and this does not wait for it. The plan is rewritten around one shift-based rounding function on (sign, mantissa, exponent, sticky), with a prototype in the issue: it agrees with the processor on all 40,344 finite add, sub and mul vectors at binary32 and binary64, in 27 seconds, and its binary64 results check by `refl`. The bridge ([[float-model-rounding-rounds-to]]) comes after this.
- 2026-12-11: Step 1 of the order landed: `lib/std/num/float/round_at.hthr` has `Format::round_at(mode, neg, m, e, sticky)` with `round_at_correct` (`RoundsTo` under a bracket of the value, generic over every format: cut, no infinity, tie-stays, precision one), `round_at_same` (any correct rounding is `Float::Same` as it) and `round_at_sign`. Proved by placing the exact half-unit count in a cell and reusing `round.hthr`'s lemmas about it (`binade_unique`, `in_cell_at`), not by a second development and not through the window; design doc §20. Probes: `lib/_tests/std/num/float/round_at_tests.hthr`, 142 `refl` theorems against exact rational arithmetic done outside the library, binary64 with ties, subnormals, the overflow threshold, a 127-bit mantissa and shifts of over a thousand places; the slowest is under a tenth of a second in the kernel, and a boolean or numeric question about a result runs wholly in the fast evaluator. Two things changed from the prototype on the way: a sticky bracket needs the precision plus one bit, not two; and the computed path may not use `le_dec` or `even_dec` ([[eval-proof-returning-decisions-stall]]). Nothing calls `round_at` yet: next is step 2, the operations.
- 2026-12-11: Step 2 of the order landed: `add`, `sub`, `mul`, `fma` and `convert` round through `round_at`. `Format::round_exact` moved from `round.hthr` to `round_at.hthr` and is now `round_at` of the dyadic's sign, mantissa and exponent, with its three theorems' statements unchanged, so `mul` and `convert` did not change. `add` and `fma` use the new `Format::round_sum(mode, x, y, z)` (`round_sum_correct`, `round_sum_sign`, `round_sum_zero`): a zero term leaves the other, a term wholly below the other's guard and round bits (`Format::far`) becomes a sticky bit, otherwise the exact sum is formed, at most three bits wider than the two mantissas together. That last part was needed, not optional: with the exact sum alone the largest binary64 value plus the least subnormal has a 2,100-bit mantissa, on which the kernel exhausts the 8 GiB rail (see the log of [[nat-wide-evaluation]]); zero plus a large value was as wide. Results: a binary64 `Float::add`, `sub`, `mul` or `fma` checks by `refl` in under 80 ms at any operands (the widest exact sum is the slowest), `scripts/float-conformance/gen_probes.py` states binary64 vectors through the operations with special values and signed zeros (the `round_dyadic_win` spelling and `WIDTH_LIMIT` are gone; division and square root at binary64 are left out until step 3), `hardware_tests.hthr` is regenerated (412 theorems, 166 of them binary64), `round_sum_tests.hthr` has 201 probes of the sum's cases against exact rational arithmetic and a negative control, and `run sweep` over all 32,288 binary64 add, sub, mul, fma and conversion vectors of the host grid agrees on every one in 133 seconds on three cores (`PER=64`). What is slow now is only what step 3 covers: binary32 `div` and `sqrt` probes take up to 1.1 s each in the kernel. Next: step 3.
- 2026-12-11: Step 3 of the order landed: division, square root, `round_rat` and literals round through `round_at`. A quotient is rounded by `Format::round_quot_at(mode, neg, n, d, e, s)` in `round_at.hthr`: scale by `2^|s|`, divide, round the quotient at exponent `e - s` with the remainder as the sticky bit. The shift is a guess that is checked, not trusted: a comparison says whether the quotient would pass `prec + 5` bits, `ldiv_fuel` then divides for exactly that many, the quotient is used if it is exact or has `prec + 1` bits, and otherwise the quotient is taken at the half-unit exponent, which is the old computation. `round_quot_at_correct` holds for every shift. `Format::quot_shift` reads a good one from the two widths; a literal estimates it from `2^16 · log₂ base` without measuring the power. `Finite::div` is `round_quot` of the magnitudes, `Format::round_rat` (moved from `round.hthr` with its four theorems) is `round_quot` of numerator and denominator, `Format::round_scaled` is `round_quot_at` with the estimated shift; `Finite::sqrt_abs` takes the root at an exponent chosen to leave it `prec + 1` bits (`sqrt_fine`), checked the same way with the old half-unit root as fallback. Every public theorem keeps its statement (`div_correct`, `div_sign`, `sqrt_correct`, `sqrt_sign`, `round_rat_*`, `round_scaled_correct`, `round_decimal_correct`, `round_hex_correct`). The literal route no longer uses the window: `literal.hthr` lost its window placement and the `rounds_beyond` section, about 430 lines for about 100. One change outside floats was needed: `Nat::ldiv_step` and `Nat::isqrt_step` compared with `Nat::le_dec`, which the fast evaluator runs by recursion on the numbers, so no division of machine-sized numbers finished in `heather eval`; they now compare with `Nat::leb` through the new `Nat::le_decb` ([[nat-wide-evaluation]]). Measured: binary64 `Float::div` checks by `refl` in 0.5 to 4 ms and `Float::sqrt` in 3 to 16 ms (a binary32 division took up to 1.1 s before, binary64 did not evaluate); the binary64 literal tests take 5 to 110 ms each, the long ones being `1e400` and the subnormals. `scripts/float-conformance/run sweep` on all 15,840 division and square-root vectors of the host grid, binary32 and binary64: every one agrees, a few minutes on three cores. `gen_probes.py` leaves nothing out now and `hardware_tests.hthr` is regenerated with binary64 division and square root (472 theorems, each under 25 ms). New probes: `lib/_tests/std/num/float/round_quot_tests.hthr` (a rational, ties, subnormals, overflow, division and root at binary64 against exact arithmetic; wrong shifts and wrong logarithms on purpose to exercise the fallback; `quot_shift` landing at the extremes of both operands). Not proved: that `quot_shift` and `sqrt_fine` always land on the fast path. The bounds are simple (two widths bracket the quotient within two bits) and the fallback makes it a speed claim only, so it is tested. One limit found: the fallback itself, a division as wide as the exponent range, runs out of the default fuel in a `refl` at binary64, so a caller of `round_quot_at` with a bad shift gets a correct function that does not evaluate there. `Format::Cell` in `round_at.hthr` is renamed `Format::GridCell`: `round_real.hthr` has a `Format::Cell` over the reals and a module importing both could not name either. Left for step 4: `window.hthr`, `rat_h`/`rat_st`/`approx_div`, `round_h`'s computed half and `dy_h` have no evaluating caller among the operations; removing them is a separate change because proofs still read some of them (`round_at_correct` is proved from `round.hthr`'s half-unit lemmas, and `round_real.hthr` imports the window).
- 2026-12-24: Closed: done. Closed binary64 add, mul, div and sqrt check by Refl() in under two seconds, also with operands 2^2000 apart; that they are correctly rounded is floating-point-formalization. lib/std/float/round/at.hthr (round_at, round_sum, round_quot), used by lib/std/float/arith.hthr
