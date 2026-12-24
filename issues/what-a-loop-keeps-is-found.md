---
title: What a loop keeps is found, where a proof needs it
status: open
labels: [elaborator, ergonomics, proofs]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Question 429 was whether a loop may say `while lo < hi keeps hi <= len(xs)`. Minus, 2026-12-24: "I feel like 99% of the time that should just be inferred if relevant or solved for via omega?"

```heather
let mut lo := 0;
let mut hi := len(xs);
while lo < hi && hi <= len(xs) {      // the second half is only there for `xs[m]`
```

**When `omega` can't prove something in the body,** and only then, guess simple claims from the text: each variable against its value at the start, and against what it is compared with. Keep those that are true at the start and that each round keeps, which `omega` answers. Throw out the others until nothing changes. Here `hi <= len(xs)` is left, since `m < hi`.

What was found is shown by the editor and by `?goal`. A word in the head of the loop is the fallback, for what can't be found.

## Done when

The binary search above is written without `&& hi <= len(xs)`, and a count over `lib/`, `bench/` and `examples/` says how many such tests went away.
