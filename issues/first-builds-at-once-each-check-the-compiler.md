---
title: Several first `heather build`s at once each check the whole compiler, and run out of memory
status: open
labels: [native,infrastructure,performance]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

With an empty cache, the first `heather build` checks the compiler, a part of the library ("This takes a minute or more, once"). Builds that start together each do that work, since none waits for another.

`scripts/test -p heather-k1-cli --test objects` starts about 14 of them. After a change of `lib/` or of the checker, on a machine with 15 GiB, the kernel killed some for lack of memory:

| Cache | Result | Time |
| --- | --- | --- |
| empty | 3 of 9 tests failed (twice, on `40ae903e1` and on the commit after `a23939052`) | 510 to 680 s |
| warm, the same code | 9 of 9 pass | 140 s |

The killed builds say nothing after "Checking the compiler", so a test looks broken that isn't. A full `scripts/test` didn't show this, probably because it checks `lib/` first.

## Done when

Those who work on object files own this. Where the checked modules of the library are kept is question 25 in [questions.md](../docs/questions.md): with one place for all projects, the check is done once.

The first build holds a lock on the cache while it checks the compiler and the others wait for it. Until then, checking `lib/` first with the same `--cache` should avoid it (not tried by itself).
