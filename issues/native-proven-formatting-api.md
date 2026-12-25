---
title: Print and read numbers in compiled programs, with proofs
status: open
labels: [x86, native, stdlib, design, lost-in-cutover]
area: heather-in-heather
created: 2026-09-28
updated: 2026-12-24
milestone: [nc-programs]
---

A compiled program that prints a number, or reads one, has to turn words into digits and back. The
previous library had both, used by `wc` and `head -n`: `put_decimal_padded` and `parse_decimal`
(`git show legacy-final-2026-12:lib/native/native_decimal.hthr`). They were tested on the largest
words and never proved. Today only the specification is left, in `lib/std/text/decimal.hthr` and `show.hthr`:

```
fn decimal(n: Nat) → List<BitVec(8)>
fn Text::right(t: Text, width: Nat) → Text
```

## What should happen

- A function on `u64` that writes the digits into a buffer, with the theorem that the buffer then
  holds `(decimal(x)).right(width)`. From the last digit to the first, `decimal_more` says it, and from the
  first to the last `Digits::whole` in `lib/std/world/tells.hthr`.
- Its inverse, which reads digits and says when the number is too large.
- Both compile with `lib/native`, for every width of number.
- Later: something as handy as C's `printf`, where each piece carries its meaning, and buffered
  output.

## Done when

`wc` can print its three counts with it, both as `"%d %d %d"` and in GNU's columns
([[static-linux-programs]]).

The text before the move to K1: `git show legacy-final-2026-12:issues/native-proven-formatting-api.md`.

## From merged issues

- [[native-decimal-io-proved]]: The proof can't evaluate decimal. It goes by the number of digits, one lemma for each round of the loop, and the reader's theorem includes the case of a number that doesn't fit.
