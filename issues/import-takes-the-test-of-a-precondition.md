---
title: An import can take away the test of a precondition in an object file
status: closed
labels: [native,compiler,elaborator]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build --obj` tests each precondition that has a `Decide` instance, and says of the others that the caller must know them. Which instance it
finds depends on what is imported. If a library brings another one for the same proposition, and the compiler has no machine code for that one, the test
is gone:

```heather
import std::data::list::buffer;
import std::finite::orders;
import std::word;
import native::native;
import native::forms;
fn plain(b: Bool, h: b == true) → u64 { 7 }
```

    Assumed about the caller:
      plain: b is 0 or 1; h: b == true

Without `std::finite::orders` it was "Tested at each call". The two instances are `Decide::eq_dec` in `std::core::bool` and `Compare::eq_test`, which
is there for every type that can be compared. On `Bool` that one compared the numbers 0 and 1, and `read` said "no word holds this number".
`Reader::test` in `crates/elab-v2-arena/src/tactics/read/guard.rs` takes the first instance that the search gives, and `Elab::guard` drops a test that
can't be read, without a word about why.

It was found on 2026-12-24, when `std::text` got the edit distance, which imports the orders, and `lib/native/machine/target.hthr` imports `std::text`.
`halved(9)` in `crates/k1-cli/tests/objects.rs` went on then, though 9 isn't even. The message and the header did say that this was only assumed.

`Bool::compare` decides `=` by `Decide::eq_dec` now, so `Bool` is repaired, and `std::text` doesn't export the orders any more. Any other type can
still lose a test in this way. The same import also changes `a < b` on words: [[finite-orders-change-less-than-on-words]].

## Done when

- A test that can't be made with one instance is tried with the others for the same proposition, or a type's own `Decide` instance comes before the one
  from `Compare`.
- `heather build` says why a precondition that has a `Decide` instance isn't tested.

**Solved** on 2026-12-24, both points: [[build-finds-other-instances]] says how.
