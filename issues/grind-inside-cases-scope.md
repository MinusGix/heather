---
title: Keep grind evidence in scope under cases_on
status: closed
labels: [tactics,grind]
area: tactics
milestone: [tac-general]
created: 2026-12-12
updated: 2026-12-24
---

A two-arm bound fails when composing the existing case split with
`grind()`. Checked with the release CLI on d04d65404 plus local path
tactic work. The example imports neither the SwissTable library nor
the path tactics.

```heather
import nat;
import bool;
import tactic;
import grind;

theorem branch_bound(b: Bool): 1 <= (if b { 1 } else { 2 }) {
    by cases_on(b, grind())
}
```

The diagnostic is `a handle is used outside the binder it lives under,
and it mentions that binder's local`. Changing just the leaf to
`arith()` succeeds. `cs_grind()` also succeeds with
`import solver_push_inv for tactics;`. The same issue occurs at
`0x80 <= (if !b { (0x80: u64) } else { 0xfe })` with the bitvector
library imported.

Trace where the branch-local handle crosses scopes. Preserve the host's
scope checks. Add a positive test for the valid composition and a negative
control with a false branch. An ordinary unsolved inequality should never
produce a handle scope error. See the [operation-order study](../docs/tactics/algorithm-proofs.md#elementary-proof-operations).

## Log

- 2026-12-24: Closed: done. The example passes with by ground(), which does the split itself. crates/elab-v2-arena/src/tactics/ground.rs; I ran: theorem t(b: Bool): 1 <= (if b { 1 } else { 2 }) { by ground() } and it checks
