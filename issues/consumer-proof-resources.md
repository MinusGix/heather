---
title: Bound elaboration cost for grouped consumer proofs
status: closed
labels: [tactics,perf]
area: tactics
milestone: [tac-general]
created: 2026-12-12
updated: 2026-12-24
---

While developing [premise inference](../docs/tactics/algorithm-proofs.md#inferring-premises),
larger variations of the SwissTable proofs exhausted resources on the
release CLI at d04d65404 plus the local tactic work. The current versions
pass. The triggers below are leads for minimization. The profiles identify
the last completed tactic call and do not identify the failing operation.

* In a standalone copy of fresh insertion, binding the old empty-count
  delta explicitly, deriving the two results with `discharge` and keeping
  the resulting pair as another local produced a stack overflow on the
  main thread after the profile for the `preserve()` default. Destructuring
  the result immediately and using the observation spelling in `CtrlWrite`
  works in the current proof.
* After replacing the counter laws with inferred arithmetic, the
  standalone insertion proof checked with `SwissValid` as its goal.
  Asking for the full result exhausted the stack when both new-byte
  equations were separate locals. Packaging them in one conjunction
  checked, as did matching their laws only inside the preservation
  default. With an explicit `witness()` before preservation the last
  completed profile was `write_fact()`. The failure is sensitive to
  which equations are in scope. Check conversion during witness
  selection in addition to the size of the generated proof.
* In a standalone copy of present removal, supplying six consumers as
  below reached an allocation failure for 4,865,392,656 bytes under the
  development cap. The profile showed repeated executions through the
  preservation defaults. The current proof asks for the reusable
  premises and lets the write defaults consume them.

```heather
let write = by discharge([ctrl_byte_at_put_same(ctrl, g0, l0, tag), ctrl_count_delta(ctrl, g0, l0, tag),
    vacant_after_write(ctrl, g0, l0, tag), valid_ctrl_put_byte(ctrl, g0, l0, tag, v.valid_ctrl),
    byte_is_full_of_ge(tag), byte_is_empty_of_ne(ctrl_byte(w, l0))]);
let ⟨here, delta, vacant, valid_ctrl, bf_new, be_old⟩ = write;
let cw: CtrlWrite(ctrl, ctrl2, g0, l0, tag) = CtrlWrite(here := here, counts := delta);
```

Use a single kernel worker, a warm cache and `HEATHER_TACTIC_PROFILE=1`.
Compare scope size, the generated proof terms, elaboration retries and
the kernel gate separately. A large grouping should check or report a
bounded refusal. Keep the independent decision and missing-premise tests.

## Log

- 2026-12-24: Closed: merged into [[grind-port]]. The proofs and tactics it measured are gone; the shape that blew up is kept as a case.
