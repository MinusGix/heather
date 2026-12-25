---
title: Read a sum as a place, such as xs[i + 1]
status: closed
labels: [native]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

`read` has no code for this loop:

```heather
fn later(m: u64, xs: List<u8>, p: m.toNat() + 1 <= len(xs)) → u8 {
    let mut t = 0;
    for i in m.toNat() { t := t + xs[i + 1]; }
    t
}
```

It says "this is a match on a number, which no word holds". The message is wrong, too: nobody wrote a match, it comes from opening `i + 1`. The same goes for `BitVec::ofNat(i + 1)`. Sums in *tests* are read ([[native-reader-sums-in-tests]]), so `if i + 1 < len(xs)` works and the load behind it doesn't.

**Why.** A place has to be in a word, and `x + 1` holds `i + 1` only if that doesn't wrap. `Reader::number` finds or makes a word for a number, and it doesn't know why the number should fit.

**What would do.** The reason is there at each such use, so `number` could be given it:

- `xs[i + 1]` comes with `h: i + 1 < len(xs)`, and a buffer that is held is shorter than 2 ^ 64. So `i + 1` fits, and with it each part of the sum.
- `BitVec::ofNat(i + 1)` needs no reason: `ofNat(a + b) = ofNat(a) + ofNat(b)` holds also where it wraps. That is one more equation next to `Form::word_for`.
- `2 * i + 1` is the same with a product by a constant.

Until then, count with a word and write `xs[i + 1]` with `i: u64`, where `+` is the one on words and its bound is a proof about `(i + 1).toNat()`.

## Done when

`later` above and `BitVec::ofNat(i + 1)` have code, in the examples, and a sum that may not fit is refused with that as the reason.

## Log

- 2026-12-24: `later` above is in [sums.hthr](../lib/native/examples/sums.hthr) with six more like it. The words for the parts are added (`Form::word_for_sum`), and a place in a buffer always fits, since the buffer is shorter than 2 ^ 64 (`Form::at_sum`). The same goes for writing, `take`, `drop`, lanes, and a product of any two words. `for i in m.toNat() + 1` is refused, and says that the sum can be larger than every word.
