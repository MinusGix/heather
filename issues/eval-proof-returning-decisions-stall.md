---
title: heather eval stalls on le_dec answering no, even_dec, and printing a rounded float
status: open
labels: [eval,perf,floating-point]
area: kernel
milestone: [math-float]
created: 2026-12-11
updated: 2026-12-11
---

Found writing `lib/std/num/float/round_at.hthr`
([[float-ops-evaluate-at-binary64]]). The kernel checks every one of these
by `refl` in milliseconds; `heather eval` does not finish them. Each was run
with `HEATHER_READ_TRACE=1` under `--limits dev,cpu=20`.

## 1. `Nat::le_dec` that answers no, on large literals

```heather
// "evaluation ran out of fuel"
fn q2() → Bool { match (9007199254740993 * Nat::pow_sq(2, 0) + 1).le_dec(9007199254740993 * Nat::pow_sq(2, 0)) { Inl(_) => True, Inr(_) => False } }
// 1 ms, "read eval: 0 steps" (the fast evaluator alone)
fn q3() → Bool { match (9007199254740993: Nat) { Zero => False, Succ(j) => (Succ(j) + 1).leb(9007199254740993) } }
```

The same comparison answering yes (`(k + 2).le_dec(F.top())` with
`k = 2^52` at binary64) evaluates at once. `Nat::le_dec` is structural
recursion on both arguments, so something shortcuts it on literals when the
answer is `Inl` and not when it is `Inr`.

## 2. `Nat::even_dec` leaves the fast evaluator

```heather
fn c2() → Bool { match Nat::even_dec((4503599627370496: Nat)) { Inl(_) => True, Inr(_) => False } }
```

This is handed to the kernel's evaluator ("read eval: 16 steps") and takes a
few hundred milliseconds and about 280 MB resident, for one parity test.
`Nat::low_bit` of the same number stays in the fast evaluator.

## 3. Printing a float built from computed arguments

```heather
// "evaluation ran out of fuel"
fn tie() → Float(binary64()) { binary64().round_at(NearestEven, False, 9007199254740993, -53, False) }
// 12,956 steps, 2 ms, fast evaluator alone
fn magof(x: Float(binary64())) → Nat { match x { Fin(f) => f.mag, Inf(_, _) => 0, NaN(_) => 0 } }
fn tie_mag() → Nat { magof(binary64().round_at(NearestEven, False, 9007199254740993, -53, False)) }
```

The value is the same; only the result type differs. With literal arguments
to `Format::round_cell` the float prints, and under `TowardPos` it prints
with a computed count, so the stall is on the path that prints a structure
with a proof field when a nearest-mode tie is decided from a computed
count. It looks like the re-evaluation of
[[computed-argument-reevaluated-in-rounding]] on the path that handles
results the fast evaluator does not return.

## What the library did about it

`round_at.hthr` uses no proof-returning decision in the computed path: its
tests are `Nat::leb(…).is_true_dec()`, `Format::canonical(…).is_true_dec()`
and `Nat::low_bit`. With those, a sweep that asks for a boolean or a number
runs wholly in the fast evaluator. `round.hthr`'s `round_h`, `mid_h`,
`none_h`, `dy_st` and `tie_h` all use `le_dec` and `even_dec`, which is one
more reason the operations built on them do not evaluate.

## Done when

- `q2` and `c2` evaluate in the fast evaluator in about the time `q3` takes;
- `tie()` prints.

## Log

- 2026-12-11: Item 1 had a larger consequence than the float rounding: `Nat::ldiv_step` and `Nat::isqrt_step` branched on `Nat::le_dec`, so `heather eval` finished no long division or integer root of machine-sized numbers. Both now branch on `Nat::leb` through `Nat::le_decb` ([[nat-wide-evaluation]], [[float-ops-evaluate-at-binary64]] step 3). `le_dec` itself is unchanged. Item 3 (printing a `Float`) still holds at this commit: the conformance sweep compares fields to a `Bool` for that reason.
