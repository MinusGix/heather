---
title: "K1 rejected declaration" where a function gets another proof of the same bound
status: open
labels: [elaborator, kernel, proofs]
area: tactics
created: 2026-12-25
updated: 2026-12-25
---

A theorem about `f(x, p)` is used for `f(x, q)`, where `p` and `q` are two proofs of the same `a <= b`. The elaborator accepts it, and then the kernel refuses the whole declaration. The message names only the line where the proof begins:

    error: K1 rejected declaration

**Where:** [`SearchTable::stop_right`](../lib/std/text/regex/line_search.hthr). It checks as it stands, with the named proof `fits(text, small)` in both places. To see the error, write `by omega` for it in one of them, with the equation it needs in scope:

```heather
fn stop(…) → u64 { find_line(…, 0, by omega) }                       // one proof
have found := next_line(…, 0, by omega, by omega, there);            // another one, and `there` speaks of the first
```

That this is the reason is a guess from what repaired it. A small example that I tried didn't show it.

**What is missing:** the elaborator should refuse it itself, and say which two proofs differ. Or they should be the same, as they are for `∥P∥` ([[any-two-proofs-in-bars]]).

## Done when

The error says which two terms the kernel holds for different.
