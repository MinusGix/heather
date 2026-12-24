---
title: With `std::finite::orders` imported, `omega` can't read `a < b` on words
status: closed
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

Recursion on a word fails for the same reason, since `decreases` doesn't get `¬(n < 2)`:

```heather
import std::word;
import std::finite::orders;      // without this line, it checks
fn down(n: u64) → u64 decreases n.toNat() { if n < 2 { n } else { down(n - 1) } }
```

The same import also took the test of a precondition such as `even(n) == true` out of object files. That is about another instance and has an issue of its own, [[import-takes-the-test-of-a-precondition]].

Seen in [edit_row_is.hthr](../lib/std/text/edit_row_is.hthr): `List::distance` needs `Compare<u8>`, and the program beside it compares words. The way around was to put the program and its facts
about words into [a file of their own](../lib/std/text/edit_row.hthr).

## Done when

Both examples check. Either `BitVec::order` is made of the same `<` that words have, and the usual one is chosen when both fit, or `omega` reads an order on words by its definition.
Related: [[decidable-relations-and-comparison]], [[bv-omega-bytes-and-comparisons]].

## Log

- 2026-12-24: Both examples check. `BitVec::order` and the usual order of words compute to the same, so the older one is taken, which is the usual one ([[instances-depend-on-import-order]]).
  `the_orders_change_nothing_on_words` in `crates/k1-cli/tests/meanings.rs` has them. `edit_row.hthr` could now be one file with its proof again.
