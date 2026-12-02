---
title: owned fn: the reflector sees lets substituted, so shared values are reflected twice
status: open
labels: [ownership,tactics,sharing]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-02
---

`owned`'s reflector reads a body through `tactic::view`, which shows a
β-redex as its contractum, so every surface `let` arrives substituted: a
value bound once and used twice is reflected twice (two `Read`s of
`text[i]`, two copies of an `if`), and the placed program grows with the
nesting of `let`s.

`owned.hthr` works round it for the two cases that made programs blow up:
a loop call (`f#run(..).a` and `f#run(..).b`) and an `if` that assigns
several locals (`(match c {…}).value.after`) are reflected once and reused
by a structural key (`render`, a term's text with locals by id; `defeq`
cannot compare handles opened under different `match` arms). Plain
subterms still duplicate: `ident_end` in
`lib/_tests/lang/ownership/owned_customers_tests.hthr` reads `text[i]` three
times.

Wanted: a `View` that shows a `let` (or a request that answers a redex's
argument and body), so a reflector binds the value once. Related:
`elaborated-let-sharing-lost`, `let-sharing-workarounds-remeasure`.

## Log

- 2026-12-02: Element reads are now shared in `owned.hthr` (`memo_read`): a `nth(…)
  .unwrap_or(…)` or `at` read reflected once is reused, keyed by the
  term's text (which spells the list's own value, so a read after a write
  is another key). `ident_end` reads `text[i]` once. Other repeated subterms
  (arithmetic, a word test's operands) still duplicate; the host-level
  `View::Let` remains the real fix.
