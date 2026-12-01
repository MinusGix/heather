---
title: stored_words' runtime links run out of conversion fuel after record-match projection aliasing
status: open
labels: [elaboration,performance,native]
area: language
created: 2026-12-01
updated: 2026-12-01
---

At `cb0ca96ce` (the integration branch with ce6608254, "A record match's arm
aliases the named projections, not the Σ walk"), checking
`lib/native/runtime/stored_words.hthr` fails, cold and with stale images
alike, and still at `86cdfaf40` (after b6a6c73db, which keeps the walk
aliases for a local scrutinee only):

```
error: `runtime fn List::u64_be_within`: the generator failed: runtime: a function's link:
an argument's type could not be compared with the expected type within the conversion
budget (1048576 steps): the comparison ran out of fuel, which is not a mismatch
  --> lib/native/runtime/stored_words.hthr:163:1
```

and the same for `List::u64_le_within`, then nine `unbound name` errors
for their uses. Every module importing `runtime_data` (e.g.
`word_map_laws`) is blocked behind it.

Bisected by hand: a binary built at 851770854 (before ce6608254) checks
the same source `ok`; the integration binary with ce6608254's `crates/`
diff reverted (`git apply -R`) checks it `ok` too. So the named-projection
aliasing of a dependent record match makes the runtime generator's link
comparison of these two functions run out of conversion fuel: the
projections presumably have to be unfolded where the Σ walk compared
structurally.

Wanted: the link comparison succeeds within budget (the projections
compared as heads first, or the generator's comparison given the
named-projection spelling it now meets), and `stored_words` checks again.
