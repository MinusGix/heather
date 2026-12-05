---
title: A second word-index write under one bound is refused: omega does not know `len(put_at(xs, …)) = len(xs)`
status: closed
labels: [ownership,ergonomics,tactics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-05
---

After one word-index write the list is `xs.put_at(i.toNat(), v, h)`, and
`omega` knows nothing of its length, so a second write under the same
test is refused:

```heather
owned fn after(xs: &mut List<u8>, i: u64) {
    if i < xs.len_u64() { xs[i] := 1; xs[i] := 2; }
}
// error: no instance for `toNat(i) < len(xs)`
```

(`xs` after the first write names the written list.) Two ways in:

- give `omega_cert`'s `length_links` (which already states
  `toNat(xs.len_u64()) <= xs.len()` per length word) a link for
  `len(put_at(xs, …)) = len(xs)` (a `List::len_put_at` lemma in
  `list_words`), as atoms of that shape appear; or
- have the statement `xs[i] := v` keep the length fact across the
  rebinding (the loop machinery's held facts do this for loops).

Literal `Nat` writes after a word write (`xs[0] := …; xs[1] := …`) hit the
same wall. Found closing issues/owned-u64-indexing-auto-bounds.md.

## Resolution (2026-12-05)

The first way in. `list_words` has `List::len_put_at` and its equation form
`List::len_eq_put_at(e: ys = xs.put_at(i, v, h)): ys.len() = xs.len()`,
whose implicits are read off the equation, so the write's own proof is never
spelled. `omega_cert::length_links` states it for each equation
`ys = xs.put_at(…)` in scope (the rebinding's `__let_eq_xs`), beside the
`len_u64_le` link, so consecutive writes under one bound — word or literal
indexes — check.

Tests: `word_put_twice`, `word_put_thrice`, `word_puts_literal` in
lib/_tests/lang/ownership/indexing_tests.hthr.
