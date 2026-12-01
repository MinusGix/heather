---
title: stored_words' runtime links run out of conversion fuel after record-match projection aliasing
status: closed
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

## Log

- 2026-12-01: Fixed by 75fb8955c ("The named-projection arm only where a chain needs it"). The cause was [[nested-exists-match-cost]]'s first commit: the record-match arm aliased named projections at every non-local scrutinee, including the matches the pattern compiler writes for a nested pattern's columns (`World { … }` in the runtime generators), whose siblings stay spelled by the walk. The two spellings then met in a link's conversion. The named route now needs a scrutinee that is neither a local nor a projection and that mentions a field or `let` an enclosing scope bound. Checked on fresh cache directories: `stored_words`, `runtime_own_callee_tests`, `runtime_depth_tests` and `eft` all pass.
