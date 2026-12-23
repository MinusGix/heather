---
title: K1 has no literal for Pair, And or Exists
status: open
labels: [frontend,elaborator,ergonomics]
area: language
created: 2026-12-22
updated: 2026-12-22
---

The library writes `MkPair(a, b)`, `MkAnd(p, q)` and `MkExists(x, h)` about
2,000 times because K1 has no shorter form for them:

- `(a, b)` is checked against a `Sigma` only. For `Pair<A, B>` it says
  `expected Sigma`, and a pattern `(a, b)` says `expected constructor`.
- `(a, b, c)` is `unsupported expression`.

`match (a, b) { (x, y) => … }` does work, so the pattern reads as if the
expression would too.

`⟨a, b⟩` does work since 2026-12-22, as a value and as a pattern. It means the only
constructor of its type and flattens to the right, as in the previous toolchain
([[conjunction-introduction-syntax]]). `(a, b)` could do the same at `Pair`. After that the library's calls can be
rewritten by a script: `docs/library/program-and-proof-style.md` §4 has the
rule they fall short of.
