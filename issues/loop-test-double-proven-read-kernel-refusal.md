---
title: A loop test reading a proven element twice (`xs.at(i) … xs.at(i)`) makes a `#body` the kernel refuses
status: open
labels: [elaboration,loops,bug]
area: language
created: 2026-12-04
updated: 2026-12-04
---

A loop's test that reads a proven element twice makes a body the kernel
refuses:

```heather
owned fn ie(text: List<u8>, n, start: u64) → u64 {
    let mut i: u64 = start;
    while i < n && i < text.len_u64() decreases (n - i).toNat() {
        if !(b'a' <= text.at(i.toNat()) && text.at(i.toNat()) <= b'z') { break; }
        i += 1;
    }
    i
}
// error: the kernel rejected `ie#run#body`: NotConvertible. this has type
// `!(!unsigned_lt_bit(at(text, toNat(i)), ofNat(97)) && …) = False` where a
// type that displays the same is expected; they differ in something the
// display does not show
```

The same with `text[i]` (a word index is `text.at(i.toNat())`). Each
`at` carries its own found bound, `h: i < xs.len() := infer`, and the two
copies are presumably found as different proof terms: a hypothesis about
the test (the branch equation the lifted body states) is built from one
elaboration of the test and checked against another, and proofs are not
definitionally irrelevant. Binding the read once (`let b = text[i];`)
works, which is what examples/owned-native/kernels.hthr's `ident_end`
does.

The elaborator should not hand the kernel an ill-typed `#body`: either
elaborate the test once and reuse the term where the equation states it,
or make the found proof deterministic for one goal in one context.
