---
title: A test with a constant times an index can't be read
status: closed
labels: [k1,native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

For the reader. A heap looks at the places `2 * i + 1` and `2 * i + 2`, so its loop has a test like this:

```heather
fn f(xs: List<u32>, i: u64) → Bool { 2 * i.toNat() + 1 < len(xs) }
```

> `read` can't make code for `2 * i.toNat()`: no word holds this number, and there is no form for it. Compute with words, and use `toNat` for what is said about them

Sums are read since [[native-reader-sums-in-tests]], without adding anything. For a product with a constant, `2 * i + 1 < n` is `2 <= n && i <= (n - 2) / 2`, which can't wrap either.
With `i + i` in the source it works today, and takes one more test.

None of the programs in [bench](../bench/README.md) has such a test. A heap sort would be a good one to add with this.

**Done when** the function above is read, and `Sum` in [sums.hthr](../lib/native/sums.hthr) has a case for a constant times a word, with `Sum::compares` proved for it.

**Done** on 2026-12-24. `Sum` has `times` and `timed`, and `Sum::compares` covers them, with constants on both sides. Section 7 of the
[design](../docs/native/compiler-design.md#7-reading-a-function) follows the function above. Two words multiplied are
[[native-reader-product-of-two-words]]. The race has a [heapsort](../bench/programs/heapsort/heapsort.hthr).
