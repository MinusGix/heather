---
title: A function with 60 operations in a row can't be read
status: closed
labels: [k1,native,reader,diagnostics]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`by read` turns a chain of operations into a term that nests with each of them. About 55 in a row are the limit:

```heather
fn f(x, y: u64) → u64 { (x * 0 + y) ⊕ (x * 1 + y) ⊕ … }    // 60 of these
fn f::native → Native(f) { by read }
```

`heather check` says only `error: cannot build module: Wire`, without a place. 50 of them work, and give 998 bytes of code.
The nesting is more than the 4,000 levels that a stored term may have (`crates/k1/src/nesting.rs`, and `Error::Wire` in
`crates/k1/src/wire.rs`), so that is about 70 levels for each `(x * k + y)` that is mixed in.

`heather build` tests for it and says that the function is too long. Two things would be better:

- Find what makes 70 levels out of three operations, probably the proof beside each one, and let it nest less.
- Name the declaration and the limit in the message. `Wire` stands for many different things.

**Done when** the function above with 500 terms is read, or the limit is somewhere that a user can understand, and `heather check` names the
declaration.

**Done** on 2026-12-24. The 70 levels weren't in the proof beside each operation. They were in what the reader keeps for the values in scope.
Every step has the types and values that are in scope there, and the ones for a step were made *out of* the ones for the step before:
`push(push(push(…, x), y), z)`, about 18 levels each time, in several places. Now each scope is written from its own trees
(`filled` and `valued` in [read.hthr](../lib/native/read.hthr)). A tree has the proof that it is complete beside it, and it is as deep as the logarithm of its size. The
trees are shared, so nothing is written out twice. Small values are written as they are, without a function of the context around them.

Reading also took time with the square of the length, because a `let` is copied into everything after it, and each use went over the whole copy again. What
was found for a term is now kept for as long as the reader runs.

The function above with 500 terms is read in 2.4 s, and so are 500 `let`s in a row. What is left is one level for each step of the code and one for its proof,
and the depth of the source's own terms. Past 4,000 levels, the message says so and names the function
(`long_functions_are_read` in [native_read.rs](../crates/k1-cli/tests/native_read.rs)):

```
f.hthr:6:1: error: the term that `f::native` was elaborated to nests more than 4000 levels deep, and none that is deeper can be stored. Split it into shorter ones
fn f::native → Native(f) { by read }
```
