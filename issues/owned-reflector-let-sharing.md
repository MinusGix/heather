---
title: owned fn: the reflector sees lets substituted, so shared values are reflected twice
status: closed
labels: [ownership,tactics,sharing]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-03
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

- 2026-12-02: Host half landed: `Redex(h)` (`tactic::redex`, `Checked<RedexInfo { value, body }>`) answers a β-redex `(λ x. b)(v)` uncontracted, its value and the λ (`Open` reaches `b` under a local), where `View` shows the contractum (`Host::redex_request`). Probed in `lib/_tests/std/tactic/decl_info_source_tests.hthr` (`applied`). But it does not reach this issue's case: a block's `let` is an *alias* (docs/language/let-and-blocks-design.md §4.4), spliced at each use and reshared as one node, never a redex, which a probe confirms (`aliased`'s body is refused; a walk of a `let` chain with an `if` finds no redex). In one scope a reflector can already memoise on handles (`issue_shared`); the duplicates here are the copies shifted under a `match` arm, which share no node. What is left is an elaboration choice, not a host request: keep a used `let` as a redex `(λ x. body)(v)` in the bodies a prefix generator reads (or record the alias's binding depth with the body), then have `owned`'s reflector bind `Redex`'s value once. Kept open for that.
- 2026-12-02: Element reads are now shared in `owned.hthr` (`memo_read`): a `nth(…)
  .unwrap_or(…)` or `at` read reflected once is reused, keyed by the
  term's text (which spells the list's own value, so a read after a write
  is another key), when the list is a local and the index plain
  (a list that is a call, `take_buf(move xs)`, is reflected each time). `ident_end` reads `text[i]` once. Other repeated subterms
  (arithmetic, a word test's operands) still duplicate; the host-level
  `View::Let` remains the real fix.
- 2026-12-03: - 2026-12-03: Two more reflector limits met by the Linux I/O filters, filed apart: [[owned-steps-loop-captures]] (a words-only loop cannot read an earlier lifted loop's result) and [[owned-conditional-write-then-use]].
- 2026-12-03: -
