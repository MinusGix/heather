---
title: Importing `std::finite::orders` changes what `a < b` means for words, and `omega` can't read it
status: open
labels: [tactics,library,classes]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::word;
import std::num;
import std::num::facts;
import std::finite::orders;      // without this line, it checks

fn smaller(a, b: u32) → u32 { if a < b { a } else { b } }

theorem smaller_is(a, b: u32): (smaller(a, b)).toNat() = min(a.toNat(), b.toNat()) {
    if h: a < b { by omega } else { by omega }
}
```

    error: omega: counterexample to a.toNat() == min(a.toNat(), b.toNat()) [min(a.toNat(), b.toNat()) = 0, b.toNat() = 0, a.toNat() = 1]

`orders.hthr` has `BitVec::order`, an instance of `Order`, and `a < b` then goes to it instead of to the usual order of words. `omega` doesn't know it, so `h` is lost without a word. Both print as `a < b`, so the
hypothesis in the goal looks right. Both compute to `a.toNat() < b.toNat()`.

A program in such a file has the other `<` too, and `heather build` may refuse it for that reason (not tried).

Seen in [edit_row_is.hthr](../lib/std/text/edit_row_is.hthr): `List::distance` needs `Compare<u8>`, and the program beside it compares words. The way around was to put the program and its facts
about words into [a file of their own](../lib/std/text/edit_row.hthr).

## Done when

The example checks. Either `BitVec::order` is made of the same `<` that words have, and the usual one is chosen when both fit, or `omega` reads an order on words by its definition.
Related: [[decidable-relations-and-comparison]], [[bv-omega-bytes-and-comparisons]].
