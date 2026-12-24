---
title: A test with a product of two words can't be read
status: open
labels: [k1,native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

For the reader, and one operation from machine code. An entry of a table with rows is at `i * width + j`:

```heather
fn f(xs: List<u8>, i, j, width: u64) → Bool { i.toNat() * width.toNat() + j.toNat() < len(xs) }
```

> `read` can't make code for `i.toNat() * width.toNat()`: a product of two numbers that are only known when the program runs can be larger than every word. Multiply words, and use `toNat` for what is said about them

With a constant factor it's read since [[native-reader-products-in-tests]]. There the largest `i` for which the product fits is known when the code is made. Here it would be `(2^64 - 1) / width`,
a division in each test, and `div` is slow.

The processor's `mul` gives both halves of the product, and the product fits if the upper one is 0. So the reader needs an operation for the upper half of a
multiplication, `High::mul(a, b)`. With it, `Sum` in [sums.hthr](../lib/native/sums.hthr) gets a case for a product of two words, and `made` tests the upper half
where it tests `x <= most(k)` today. The rest of the proof stays.

What works today: a proof that the product fits, and then `i * width + j < n` on words.

**Done when** the function above is read, without a division.
