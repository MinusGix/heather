---
title: heather build can test a precondition with another instance than the file has
status: open
labels: [k1,native]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather build` asks for the test of a precondition in a module of its own, which imports the compiler besides the file. What the compiler imports has instances too, and the search can prefer one of those.

*Example, on `claude/next` at 40ae903e1:*

```heather
fn even(n: u64) → Bool { n % 2 == 0 }
fn halved(n: u64, h: even(n) == true) → u64 { … }
```

In the file, `even(n) == true` is decided by `Decide::eq_dec`, which compares two `Bool`s. In the module of `heather build` it was decided by `Compare::eq_test<Bool>`, because `std::finite::orders` had come in through the compiler.
That instance turned both into a `Nat` first, which can't be compiled. So the precondition wasn't tested any more, and was listed under "Assumed about the caller". No claim was false, but a caller who relied on the test lost it, with no error.
`preconditions_are_tested_before_anything_else` in `crates/k1-cli/tests/objects.rs` found it.

**Repaired for `Bool`:** its `Compare` instance decides `=` by `Decide::eq_dec` now. The same can happen with the next type that gets a second instance.

**What would solve it:** find the test where the function is declared, with the instances of that file. Then a file means the same for `check` and `build`.

Another way is to try all instances that fit until one can be compiled. That hides which one is used.

**Done when** adding an import to the compiler can't change which test a precondition gets, with a small case for it.
