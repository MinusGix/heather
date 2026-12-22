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
- `⟨a, b⟩` parses to a call of `AnonCtor` and says `define AnonCtor in scope to
  use ⟨…⟩`.

`match (a, b) { (x, y) => … }` does work, so the pattern reads as if the
expression would too.

`⟨…⟩` could select the only constructor of the expected type, flattening to
the right, as the previous toolchain did ([[conjunction-introduction-syntax]]),
and `(a, b)` could do the same at `Pair`. After that the library's calls can be
rewritten by a script: `docs/library/program-and-proof-style.md` §4 has the
rule they fall short of.
