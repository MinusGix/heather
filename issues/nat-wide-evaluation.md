---
title: Evaluate Nat::pow and Nat::ldiv at binary64 sizes
status: closed
labels: [nat,evaluation,floating-point]
area: mathematics
milestone: [math-float]
created: 2026-10-26
updated: 2026-12-24
---

Two of `nat.hthr`'s workhorses stop evaluating near a thousand bits, which
is where binary64 lives (its grid is `2^-1075`, its overflow limit
`2^1024`). Probes on master at 9486d1a, `heather check --cache`, release:

- **`Nat::pow(2, n)` fails from `n` ≈ 1024.** `pow(2, 1020)` evaluates,
  `pow(2, 1030)` is `OutOfFuel` in a few thousand steps. `pow` is
  `a.pow(k) * a`, one native evaluator re-entry per exponent step, so it
  meets `NATIVE_DEPTH_LIMIT` ([[eval-native-frame-size]]) rather than the
  fuel. Binary exponentiation (halve the exponent, square, multiply by the
  low bit) evaluates `2^2047` and `10^300` in about ten milliseconds each.
- **`Nat::ldiv` fails on a 1050-bit numerator.** `ldiv_fuel` matches
  `n { Zero => …, Succ(k) => … Succ(k).half() … }` inside its recursion and
  returns a `DivMod`, which is the pattern
  [[kernel-fold-probe-evaluates-recursive-arms]] describes. The same
  division spelled with `n.is_zero()`, the low bit as `n - n.half() * 2`
  and the remainder doubled as `r * 2` divides `2^1050 · 12345` by
  `10^300` in about a second, with fuel bounded by the quotient's width
  rather than the numerator's.

Consequence: `Format::round_rat` and `round_h` do not evaluate at binary64
at all (`rat_q` is `pow(2, 1075)`, `limit_h` is `pow(2, 2046)·…`, and
`e_of` searches 2046 exponents over a 1075-bit `h`). binary32 evaluates.

## Proposal

- `Nat::pow_sq` (binary exponentiation) with `pow_sq = pow`, and use it
  wherever a library function raises to a format-sized exponent.
- `ldiv`'s recursion respelled as above, keeping `ldiv_div`/`ldiv_mod`;
  plus a quotient-width-fuelled variant whose spec assumes `n < d · 2^k`.

The underlying kernel limits are [[eval-native-frame-size]] (the depth
budget `pow` meets) and [[kernel-fold-probe-evaluates-recursive-arms]] (the
exponential `ldiv`); fixing those makes the library respellings optional.
[[float-literal-entry]] is paused on this. Its branch
(`claude/project-thread-vja39m`) already has `Nat::pow_sq` with
`pow_sq_eq` and the quotient-width `Nat::ldiv_fuel` with
`ldiv_fuel_bounded`, checked.

## Log

- 2026-10-26: after the kernel fixes (#185, #187) `pow(2, 1075)` evaluates,
  but `pow(2, 2046)` and a full-width `ldiv` of a 1076-bit numerator still
  stop, so `round_rat` at binary64 still does not. [[float-literal-entry]]
  landed `Nat::pow_sq` (`pow_sq_eq`) and the quotient-width `ldiv_fuel`
  (`ldiv_fuel_bounded`) and routes literals through windows instead;
  `round_rat` itself is unchanged ([[float-round-rat-division-cost]]).
- 2026-12-10: A second customer (docs/surveys/sequent-hol-isa-survey.md §5): the x86 model's `DIV r64` is `div_quotient`, `Nat::ldiv` on a 128-bit dividend, and `heather eval` does not finish one such division inside the `dev` CPU rail. A 74-bit by 40-bit `Nat::ldiv(12345678901234567890123, 987654321987)` alone runs past 60 CPU-seconds in the untrusted evaluator, while `Nat::ldiv(1000, 7)` is a few thousand steps. So the failure starts far below binary64 sizes, and it is in `crates/run` as well as the kernel. It blocks replaying hardware observations of `DIV` ([[x86-hol-observation-replay]]).
- 2026-12-11: More customers, from checking floats against hardware (`scripts/float-conformance/`, `scripts/hol-import/run replay`): (1) No spelling of division is cheap in both evaluators. `heather eval`'s fast evaluator runs `Nat::div` on numerals under 128 bits and hands a run with any wider number to the kernel's evaluator; it takes ten seconds for the 31-bit `(2000000000).ldiv(8388608)` and does not finish a 64-bit `ldiv` in a minute. The kernel's evaluator runs `ldiv`, `half`, `shr` and `low_bit` at any width in milliseconds and runs `Nat::div(2000000000, 8388608)` out of fuel. The generated x86-64 model rounds floats by bisecting with `DIV` and `MOD` by powers of two on numbers 150 to 300 bits wide, so its float arithmetic ran in neither; the importer now writes those as shifts (`h_div_pow2`, proved equal to `div`), which unblocked binary32. A division by anything else (`DIV r64`) is still stuck. (2) binary32 operations are not cheap when the operands are far apart: `Float::add` of `2^127` and the least subnormal takes about half a second and 370 MB in `heather eval`, and the evaluator keeps what each term of a list allocated, so a file of 25 such sums passes 3 GiB. (3) The generated model's binary64 rounding (`sq_f64_round_magnitude`, a 63-step bisection over 1074-bit units) exhausts 8 GiB within seconds. (4) `Format::round_dyadic_win` is the one binary64 route that evaluates, and it is priced by how far apart the terms of the exact sum lie, since `Dyadic::add` writes the sum at the lesser exponent: under a tenth of a second when they are within 256 bits, seconds at a few hundred, and `OutOfFuel` in the kernel at 2098 (the largest binary64 value plus the least).
- 2026-12-11: When this is fixed, rerun the two hardware checks that it cuts short, both of which resume and report what still has no answer: `scripts/float-conformance/run sweep` over the host and corpus vectors (then drop the `round_dyadic_win` detour in `gen_probes.py` so binary64 results go through `Float::add` and the rest, division and square root included, and regenerate `hardware_tests.hthr`), and `scripts/hol-import/run replay` with `CORPUS=fp,avx_fp` for the 374 floating-point observations and the four `idivq` ones the generated model has not been run on.
- 2026-12-11: Two more kernel measurements at binary64 widths, from moving the float operations onto `round_at` ([[float-ops-evaluate-at-binary64]]). `Nat::width` (`width_fuel(n, n)`: fuel is the number itself, and the arm matches `n` and halves `Succ(k)`) costs 4 ms on a 128-bit numeral, 21 ms at 256 bits, 110 ms at 512, 950 ms at 1,024, with the step count only doubling each time, and on a 2,100-bit numeral it exhausts the 8 GiB `dev` rail: `theorem w(): Nat::width(N) = 2099 { refl }` for `N = (2^53 - 1) * 2^2045 + 1`. `Nat::shr(N, 2045)` takes 2.6 s and `Nat::pow(2, 2045)` 0.5 s (`pow_sq`: 3 ms). The float operations no longer meet such numbers (a far-apart sum keeps a sticky bit instead of a wide mantissa), so this blocks nothing there now, but any caller of `width` on a wide numeral does. Also done from the 2026-12-11 entry above: `gen_probes.py` no longer uses `round_dyadic_win`, the sweep of the binary64 add, sub, mul, fma and conversion vectors was rerun (32,288 agree, none without an answer), and `hardware_tests.hthr` is regenerated. Still waiting on division: binary64 `div` and `sqrt` vectors, and the `fp`/`avx_fp` replay.
- 2026-12-11: `Nat::ldiv_step` and `Nat::isqrt_step` now compare with `Nat::leb` through `Nat::le_decb(n, m): n <= m ∨ ¬(n <= m)` (`leb_sound`/`leb_complete` on `is_true_dec`) instead of `Nat::le_dec`. `le_dec` recurses on its arguments in the fast evaluator, so `heather eval` did not finish `ldiv` or `isqrt` on 50-bit numbers; `leb` is a primitive there. After the change a 58-bit `ldiv_fuel` and a 109-bit `isqrt` take milliseconds in both evaluators, and a division of two 1,130-bit numbers for 70 quotient bits takes about 0.1 s in the kernel. This is what let float division, square root and literals move to the shift-based rounding ([[float-ops-evaluate-at-binary64]] step 3). Still open here: a full-width `ldiv` of a 1,075-bit numerator (the float fallback at binary64) runs out of fuel in a `refl`, and `le_dec` itself is unchanged, so any other definition that branches on it has the same trap in the fast evaluator.
- 2026-12-24: Closed: done. pow(2, 20000), the width of 2^2045 and dividing 2^1050 by 10^300 all check by Refl() in about a second; omega on large literals is a tactics issue of its own. lib/std/num/nat.hthr (pow, pow_sq, ldiv, width, isqrt)
