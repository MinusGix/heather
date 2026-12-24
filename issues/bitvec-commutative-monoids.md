---
title: Words have no CommMonoid instance for ⊕, | and &
status: closed
labels: [k1,stdlib,bitvec,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`lib/std/data/bitvec/ring.hthr` has instances of `CommMonoid<BitVec(n)>` for `+` and `*`, and `order.hthr` has one for the smaller of two. There is none for `⊕`, `|` and `&`:

```heather
fn both(xs: List<u64>) → u64 {
    let mut h = 0;
    for x in xs { h := h ⊕ x; }
    h
}
```

> there is no instance of `CommMonoid<u64>(|x, y| x ⊕ y)`

The [proposal for vectors](../docs/native/vectors-in-the-source.md) finds out by this instance whether a loop can add up several places at once. So this loop would stay slow, although nothing is in the way. Tried with a prototype of the reader.

**Done when** the three instances are there, and `CommMonoid` for the larger of two words, next to the one for the smaller.

## Log

- 2026-12-24: Done. lib/std/data/bitvec/bitwise.hthr has the instances for ⊕, | and &, and order.hthr the one for the larger of two, BitVec::umax. lib/std/data/lanes/word.hthr imports all of them, and crates/k1-cli/tests/lanes.hthr has loops that find them.
