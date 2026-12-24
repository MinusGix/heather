---
title: A test with a sum next to a length can't be read
status: open
labels: [k1,native,reader]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For the reader. `i.toNat() <= len(xs)` is a comparison of two words. With one more on either side it isn't:

```heather
fn f(xs: List<u32>, i: u64) → u32 { if i.toNat() < Succ(len(xs)) { 1 } else { 0 } }
```

> `read` can't make code for `Succ(len(arg1))`: no word holds this number

```heather
fn g(xs: List<u32>, i: u64) → u32 { if i.toNat() < len(xs) + 1 { 1 } else { 0 } }
```

> `read` can't make code for `match arg1 { Nil => 0, Cons(_, _) with (ih) => Succ(ih) }`: this is a match on a number, which no word holds. Test a word instead

Such tests come up in every loop that takes several items in one round, `while i.toNat() + 2 < len(xs)`, and with buffers that have one word more than
a list, `Buffer(u32, Succ(len(ys)))`. In [bench](../bench/README.md) they are in `base64_lent` and `levenshtein`.

With a constant on the smaller side, `i + 2 < len` is `2 < len && i < len - 2`, which can't wrap. With one on the larger side, `i < len + 1` is
`i <= len`. If a sum can't be put into words, the message could show the user's `i.toNat() + 2`, and not the `match` that it stands for.

**Done when** both functions are read, or the message names the sum and says what to write instead.
