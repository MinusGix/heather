---
title: bytes_level_plan_tests: two refl theorems run out of kernel fuel on master
status: closed
labels: [tests,kernel,native]
area: infrastructure
created: 2026-12-07
updated: 2026-12-13
---

On origin/master (0de4810), `heather check --cache` of
lib/_tests/native/bytes_level/bytes_level_plan_tests.hthr refuses two `refl`
theorems with a kernel OutOfFuel ("checks only with up to 8 times the
budget"): `join_pass_agrees` (line 740) and `nested_pass_planned` (line 754).

Seen in a full-library sweep while landing Tactic Upgrade 3 and reproduced
on a clean master worktree with a separate cache dir, so it is independent of
that change. Either split the computations into stage theorems
(docs/proof-patterns.md) or find what grew the evaluation.

## Log

- 2026-12-13: Split join_pass_agrees into kernel checks of the source and native answers, then compose both at 207. The nested planner already stages its two attempts. Both pass the normal kernel budget in bytes_level_plan_tests.hthr.
