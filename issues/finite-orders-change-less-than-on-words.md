---
title: With `std::finite::orders` imported anywhere, `heather build` no longer tests some preconditions, and `omega` can't read `a < b` on words
status: open
labels: [native,tactics,library,classes]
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

## A precondition is assumed and not tested

```heather
import std::word;
import native::native;
import native::forms;
import std::finite::orders;      // without this line, the condition is tested

fn even(n: u64) → Bool { n % 2 == 0 }
fn even_native → Native(even) { by read }
register native even_native;
fn halved(n: u64, h: even(n) == true) → u64 { if even(n / 2) { n / 2 } else { n / 2 + 1 } }
```

`heather build … --export halved` says `Tested at each call, which stops the program if it doesn't hold`. With the import it says `Assumed about the caller`, and `halved(9)` returns to C as if nothing were wrong.
The output is honest and the theorem still holds, but nobody reads that line again after the first build.

The import needn't be in the file. On 2026-12-24 `std::text` exported a module that imports the orders, the compiler imports `std::text`, and so **no** program had this test
(`preconditions_are_tested_before_anything_else` in `crates/k1-cli/tests/objects.rs` failed). `std::text` doesn't do that now, but a program that imports the orders for a reason of its own still loses the test.
Which instance the search for a test takes instead hasn't been looked at. `std::finite::compare` alone does no harm.

Seen in [edit_row_is.hthr](../lib/std/text/edit_row_is.hthr): `List::distance` needs `Compare<u8>`, and the program beside it compares words. The way around was to put the program and its facts
about words into [a file of their own](../lib/std/text/edit_row.hthr).

## Done when

Both examples do what they do without the import. For the first one, either `BitVec::order` is made of the same `<` that words have, and the usual one is chosen when both fit, or `omega` reads an order on words by its definition.
Related: [[decidable-relations-and-comparison]], [[bv-omega-bytes-and-comparisons]].
