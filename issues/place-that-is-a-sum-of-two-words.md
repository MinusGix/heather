---
title: xs[i.toNat() + j.toNat()] and xs[i.toNat() + 1] compile
status: open
labels: [native,compiler]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

A place that is a sum has to be added as a word:

```heather
fn one(xs: List<u8>, i, gap: u64, there: i.toNat() + gap.toNat() < len(xs)) → u8 { xs[i.toNat() + gap.toNat()] }
```

```
`read` can't make code for `match arg2 … { BNil => 0, BCons(_, bit, _) with (ih) => … }`: this is a match on a number, which no word holds
```

It is the same for `Lanes::load(xs, i.toNat() + gap.toNat(), 64, there)` and for `xs[i.toNat() + 1]`.

`(i + gap).toNat()` works, with a proof that the sum fits in a word, and `bench/programs/find_word` writes that. The proof is there already where `there` is known, since a buffer is shorter than 2^64. So the reader could write the sum as a word itself, with this proof. And the message should say that the number is `gap.toNat()`, and what to write.

In a test such a sum is read since [[native-reader-sums-in-tests]]. This is the same for a place.
