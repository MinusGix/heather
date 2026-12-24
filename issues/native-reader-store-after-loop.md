---
title: A store into a buffer right after a loop can't be read
status: closed
labels: [k1,native,reader]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For the reader. A loop gives back a buffer and a word, and the next thing is a store into that buffer:

```heather
fn f(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs)) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    let mut j = 0;
    while j < n { a[j] := 0; j := j + 1; }
    if 0 < n { a[0] := 1; }
    a.items
}
fn f::native → Native(f) { by read }
```

> `read` can't make code for `Loop::run(Loop::mk(…), (Buffer::mk(arg1, arg3), 0)).fst.items`: this is not there at run time (in `Buffer::set`, used by `f`)

It is the same on `master` and on the branch that reads each loop once ([[native-reader-one-loop-for-all-values]]). These work: another
loop after the loop instead of the store, also one that goes on with `j`, and a loop inside a loop with nothing after it.

Of the programs in [bench](../bench/README.md), `insertion_sort`, `sieve`, `levenshtein` and `add_big_to` have such a store. `merge` has a call
that gets the buffer after a loop, with the same message, and so does a function that is called with `&mut a`. A sort that puts its word down after
the inner loop is the usual way to write one, so this comes first of what is still refused.

**Done when** the function above is read, and those five programs get to the next stage.

## Closed

The reader now keeps everything that a loop gave, so the store finds the buffer and `j` in registers. [once.hthr](../lib/native/examples/once.hthr) has this program (`mark_end`), with a
theorem that its code has one loop and two stores. `insertion_sort`, `sieve`, `merge` and `add_big_to` are read. `levenshtein` had its other reason left, [[native-reader-sums-in-tests]].
