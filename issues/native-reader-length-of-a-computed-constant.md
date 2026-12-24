---
title: The length of a computed constant can't be read
status: open
labels: [k1,native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

For the reader. A constant that is computed can be passed, but its length can't be asked for:

```heather
fn f(n: u64) → Bool { n.toNat() <= len(b"He" ++ b"llo") }
```

> `read` can't make code for `b"He" ++ b"llo"`: this takes a buffer or word apart one piece at a time. Use a loop over its places (in `len`)

The same holds for `len(drop(b"Hello", 1))`, and so for `take(drop(b"Hello", 1), n)`, which tests `n` against that length. `len(b"Hello")` works. A number that depends on nothing is a constant, whatever it is computed with.

**Done when** `f` is read, and compares `n` with 5.
