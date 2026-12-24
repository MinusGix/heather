---
title: heather build can test a precondition with another instance than the file has
status: closed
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

**Solved:** the reader tries all ways to decide a precondition until one has code, in an order that doesn't depend on imports (`Ways` in `crates/elab-v2-arena/src/instance.rs`):
1. instances of `std::core` and of the modules that declare what the precondition is about
2. the rest of `std`
3. all others, by the names of their modules

Each decision that another one needs is chosen for itself, so `P ∧ Q` takes as many tries as `P` and `Q`. If no way has code, the output names the function that is missing.

`an_import_never_decides_what_is_tested` in `crates/k1-cli/tests/objects.rs` imports three more instances: for `=` on `Bool` and `<` on words without code, and one with code for `=` on `u64`. The object file is the same, byte for byte. [[import-takes-the-test-of-a-precondition]] asked for the same.

**What an import can still change:** the test of something that only instances outside of `std` decide, if a file imports two of them that both have code. Then the module that comes first by name is chosen. Both are proved to decide the same.

The body of a function is another matter: `n % 2 == 0` there takes the instance that its own file finds, as in all of Heather, and that is what the code computes.
