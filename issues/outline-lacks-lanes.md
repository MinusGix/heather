---
title: The library check fails on claude/next: the outline of ownership has no case for lanes
status: open
labels: [native,ownership,regression]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

At `5d1d4452`, `scripts/test` on `claude/next` stops at the check of `lib/`, before any test:

```
lib/native/owning/proofs/shown.hthr:79:17: error: missing arm
                match t {
                ^^^^^^^^^
1 error in 1 file. 9 other files were not checked, since they import one with errors
```

To see it alone:

```bash
scripts/capped target/release/heather check --root lib --cache target/k1-cache --deny-axioms lib/native/owning/proofs/shown.hthr
```

Two branches met. `82696135` (ownership, the outline) has a `match` over all types in `Kept`, and `9e06e38d` (vectors) added the type `lanes(n, k)`. Each
of the two checks without the other. Whoever knows the outline has to say what a register with lanes holds there. `ef40c601` answers it for the
ownership check: "a value of lanes is a number too, with each lane as a digit".

## Done when

- The library check passes on `claude/next`.
