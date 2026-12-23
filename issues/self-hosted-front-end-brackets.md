---
title: The front end written in Heather doesn't read ⟨p, q⟩
status: open
labels: [k1,frontend]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

`lib/k1` parses and elaborates five files of `lib/std/core` (`logic`, `bool`,
`option`, `pair` and `result`) in `crates/k1-corpus/tests/k1_in_k1.rs`. Its parser
has no `⟨…⟩`, so these five files write `And::mk(p, q)` where the rest of the
library writes `⟨p, q⟩`. See [[self-hosted-compiler]] and
[[constructors-without-mk]].

- [ ] Tokens for `⟨` and `⟩`, and the term and pattern in `lib/k1/syntax`.
- [ ] Build the only constructor of the expected type in `lib/k1/elab`.
- [ ] Write the five files like the others.
