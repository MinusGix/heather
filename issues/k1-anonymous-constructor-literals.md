---
title: Tuples of three or more
status: open
labels: [frontend,elaborator,ergonomics]
area: language
created: 2026-12-22
updated: 2026-12-23
---

`(a, b, c)` is `unsupported expression`. It should be `(a, (b, c))`, as
`⟨a, b, c⟩` is `⟨a, ⟨b, c⟩⟩`, also as a pattern. The library nests a few hundred
pairs by hand, most of them in the translated `lib/x86`.

## Log

- 2026-12-22: `⟨a, b⟩` works as a value and as a pattern
  ([[conjunction-introduction-syntax]]).
- 2026-12-23: `(a, b)` makes a library `Pair` also where no type is expected. It
  used to make a kernel `Sigma` there. The library now writes all its pairs and
  conjunctions this way ([[constructors-without-mk]]).
