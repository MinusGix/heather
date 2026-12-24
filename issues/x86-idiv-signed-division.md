---
title: "Signed words: i64 and its operators"
status: open
labels: [native, x86, runtime-fn, lost-in-cutover]
area: heather-in-heather
milestone: [nc-numbers]
created: 2026-11-08
updated: 2026-12-24
---

Signed words exist and can hardly be used. Someone writes a function on 64-bit signed numbers:

```
import std::num;
import std::data::bitvec::sint;

fn half(a: SInt(64)) → SInt(64) { a / SInt::ofNat(2) }
```

and gets

```
error: `/` has no meaning on `SInt(64)`. Give it one with an instance of `Operator::Div` from `std::num::operators`
```

The same happens for `+`, `-`, `*`, `%`, `<` and `-a`. The names `i8` to `i64` are gone too. The previous library
had both. The functions behind them are still there (`SInt::add`, `SInt::lt_bit`, … in
`lib/std/data/bitvec/sint.hthr`), and so is `BitVec::sdiv`.

The compiler's side is done: `by read` takes `SInt::add` and `BitVec::sdiv`, and division, signed
and unsigned, at every width was compared with C 200,000 times (`docs/native/compiler-design.md`
§10).

## What should happen

- `i8`, `i16`, `i32`, `i64` as names, and the operators and the order on `SInt(n)`, with negative
  numerals.
- The laws that `omega` and `bv_decide` need for goals with these operators.
- What `/` gives for a zero divisor and for the smallest number divided by −1 is said where `/` is
  defined. The processor traps on both, so the compiler needs a test or a proof there.

## Done when

`half` checks, is read by the compiler, and gives the same answers as C's `/` on `int64_t`.

The text before the move to K1: `git show legacy-final-2026-12:issues/x86-idiv-signed-division.md`.

## From merged issues

- [[runtime-signed-extend-divide]]: Widening a signed word (`MOVSX`) belongs to it too. `IDIV` stops the program for a zero divisor and for the smallest number divided by -1, so both need a test or a proof.
