---
title: A second word-index write under one bound is refused: omega does not know `len(put_at(xs, …)) = len(xs)`
status: open
labels: [ownership,ergonomics,tactics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-04
updated: 2026-12-04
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
