---
title: A function with 60 operations in a row can't be read
status: open
labels: [k1,native,reader,diagnostics]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`by read` turns a chain of operations into a term that nests with each of them. About 55 in a row are the limit:

```heather
fn f(x, y: u64) → u64 { (x * 0 + y) ⊕ (x * 1 + y) ⊕ … }    // 60 of these
fn f_native → Native(f) { by read }
```

`heather check` says only `error: cannot build module: Wire`, without a place. 50 of them work, and give 998 bytes of code.
The nesting is more than the 4,000 levels that a stored term may have (`crates/k1/src/nesting.rs`, and `Error::Wire` in
`crates/k1/src/wire.rs`), so that is about 70 levels for each `(x * k + y)` that is mixed in.

`heather build` tests for it and says that the function is too long. Two things would be better:

- Find what makes 70 levels out of three operations, probably the proof beside each one, and let it nest less.
- Name the declaration and the limit in the message. `Wire` stands for many different things.

**Done when** the function above with 500 terms is read, or the limit is somewhere that a user can understand, and `heather check` names the
declaration.
