---
title: owned fn: `return` from inside a `for`/`while`
status: open
labels: [language,ownership,ergonomics]
area: language
milestone: [lang-sequencing,nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

Guard-clause `return` works in an `owned fn` and compiles
(`if n == 0 { return 7; } n + 1`), and `continue`/`break` work in its
`for` and measured `while` loops. A `return` from inside a loop does not:

- inside a `for` over a list, the reflector refuses it
  (`lib/lang/ownership/owned.hthr`: "a `return` from inside a `for` over a
  list is not reflected yet: `break` out, then return after the loop"),
  though the pure lowering (`ForStep`'s `Return`) elaborates;
- inside a `while`, the parser refuses it
  (docs/language/sequencing-surface-design.md §5.3: it would thread a
  `ForStep` through `f::run`'s result).

Found writing [[owned-surface-ergonomics]]'s probes: a scanner's
`for b in text { if b == b'x' { return i; } i += 1; }` has to be a `break`
and a flag or a second test after the loop.

## Done when

`owned fn find_x(text: List<u8>) → u64 { let mut i: u64 = 0; for b in text
{ if b == b'x' { return i; } i += 1; } i }` compiles with
`heather compile-owned`, and a `return` inside a measured `while` is
lowered (or its refusal names this issue).
