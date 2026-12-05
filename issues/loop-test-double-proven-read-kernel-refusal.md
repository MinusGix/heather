---
title: A loop test reading a proven element twice (`xs.at(i) … xs.at(i)`) makes a `#body` the kernel refuses
status: closed
labels: [elaboration,loops,bug]
area: language
created: 2026-12-04
updated: 2026-12-05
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

## Resolution (2026-12-05)

The two copies were the `#body`'s test and the lifted obligation's statement
of the `if`'s equation (`__dec_meq0: test = False`), each finding `at`'s
bound by its own `omega` run in a different context. `measure::lift_found`
exists to make such proofs one term, but it skipped these: it lifted only
defaults that are context searches (`:= bv_omega`), not a solver (`h: i <
xs.len() := infer`) that resolution leaves to `arithmetic_default`, and its
pre-scan did not look inside `decide_bit<P>()`'s proposition. Now:

- `ParamMeta::searches_context` counts a solver whose goal is an order, and
  `arithmetic_default`'s answer is recorded as a default goal (searched by
  `known`), so the read's bound is lifted into `f#run#found_N`;
- the pre-scan walks `OfExpr` type arguments, as the rewrite already did;
- `word_index` passes a bound given by name (`h := …`) on to `at`/`put_at`;
- an index read's guard asks for the goals without lifting them, so each read
  is lifted once (it was lifted twice).

Tests: `lower_run`, `lower_run_at` in
lib/_tests/lang/ownership/indexing_tests.hthr; examples/owned-native/kernels.hthr's
`ident_end` reads `text[i]` in its test directly.
