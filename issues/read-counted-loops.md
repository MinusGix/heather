---
title: `by read` refuses for loops over a number or a list
status: closed
labels: [native,compiler,proofs]
area: heather-in-heather
created: 2026-12-22
updated: 2026-12-22
---

`by read` takes the loop that a `while` over words becomes ([decided.hthr](../lib/native/examples/decided.hthr) writes it out),
but refuses a `for`. A `while` itself doesn't get that far yet: `omega` can't show that the distance left goes down. With the elaborator of
`claude/loop-elaboration-db2c64`, where both become the library's loop:

| Source | Refused because |
| --- | --- |
| `for i in n { … }`, with `n: Nat` or `n = BitVec::toNat(w)` | no word holds the counter, which is a `Nat` |
| `for x in xs { … }` | the state is the rest of the list, which is taken apart one item at a time |

Both are the natural way to write `sum`, `memcpy` and CRC-32, so they matter more than their number suggests.

The reader applies theorems, so each needs one, and no change to the reader's idea of a loop:

- `Loop::run(Loop::count(BitVec::toNat(w), body), MkPair(0, s))` equals a loop whose state has a word
  `i`, with the body at `BitVec::toNat(i)`.
- `Loop::run(Loop::each(body), MkPair(xs, s))` equals the counted loop over `len(xs)` whose body
  gets `at(xs, i, …)`. The length has to be in a word already, so this needs that word and its proof.

`register native` takes such an equation today when the right side is made of forms that can be read
(`greatest_is` in [shapes.hthr](../lib/native/examples/shapes.hthr) is one). Whether it can when the theorem has a function
argument with bound variables, like `body`, has not been tried.

## Done when

`sum` written with `for x in xs`, and a counted loop to a word, are read without a proof by hand.

## Log

- 2026-12-22: Done, with theorems and no new case in the reader. `for i in w` over a word counts with a word (`Loop::count_by`).
  `counts_by_word` turns a count to `BitVec::toNat(w)` into that, and `each_counts` turns `for x in xs` into a count over the
  places. Both have `register native` in [forms.hthr](../lib/native/forms.hthr). A theorem with a function argument works there. The
  length of a list has to be in a register, which it is for a buffer that is passed. `for i in n` over a `Nat` that no term in the loop ties to
  a word is refused: write `for i in w`.
