---
title: Decimals, 7u8, and number patterns on words
status: open
labels: [syntax, elaborator, numbers, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Whole numbers can be written as `255`, `0xff`, `0b1010` and `1_000`, and the type around them
decides what they are. Three forms are refused:

```heather
import std::core; import std::num; import std::algebra; import std::word;
def a: Rat = 1.5;                                          // bad natural
def b: u32 = 0xffu32;                                      // bad natural
fn c(x: u8) → Bool { match x { 7 => true, _ => false } }   // numeric pattern requires Nat
```

The old checker took the first two. `1e3` and `2.5e3` are refused too, and so were read before.

## Wanted

- **Decimals.** `1.5` and `2.5e3` belong to a class, as `300` does through `of_nat as 2`
  ([class-notation-design.md](../docs/language/class-notation-design.md)). In `Rat` the value is exact.
  In a float format it is rounded to the nearest, and a warning says so if the value isn't exact.
  With `x / y` ([[k1-math-notation]]) a field could read `1.5` as `15 / 10`.
- **Hexadecimal floats**, `0x1.8p3`, for exact constants. The old library had them, with a proof that printing
  and reading give the same float back ([[float-literal-entry]]).
- **Suffixes.** `7u8` is `(7: u8)`, which works today. The old library had about a thousand. They matter where
  nothing else says the type, as in `let mut n := 0u64;`. The names are `u8` to `u64` and `i8` to `i64`.
- **Number patterns on words**, and `0xff` and `b'a'` in patterns. `if x == 7` works today. The
  match should become a test and not a chain on `Nat`, which is also what
  [[number-pattern-depth]] asks for. Characters and strings in patterns are [[string-char-spec-types]].

A number whose type is only known later is [[number-in-a-nested-generic-call-k1]].

## From the audit of 2026-12-24

- The old library had suffixes in 25 files, and decimals mostly in its tests of floats. Good test cases: `git show legacy-final-2026-12:lib/_tests/std/num/float/literal_tests.hthr`.

## Done when

The three lines above check, `300u8` says that the largest is 255, and `by read` compiles a match on a byte.
