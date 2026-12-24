---
title: omega/bv_omega respell atoms, re-running a solver default inside its own search
status: closed
labels: [tactics,elab,perf]
area: tactics
created: 2026-12-03
updated: 2026-12-24
---

`omega` / `bv_omega`, run as a solver default (`h: i < xs.len() := infer`,
`arithmetic_default` in crates/elab/src/lib.rs), re-elaborate the atoms of
the hypotheses they read from surface syntax (`lower_let_annotation` of a
`__bv_range_k` hypothesis). An atom that is an application whose own proof
argument is a solver default (`xs.at(i)`) then runs the default again.

Under `owned fn`'s let binders each `let`'s equation `__let_eq_a : a =
xs.at(…)` is in scope, so the nested default reads the same equation and
recursed without end: two let-bound `at` reads at different offsets
(lib/_tests/lang/ownership/indexing_tests.hthr `two_at_lets`) nested 80+
searches deep before the CPU rail. The default is now not re-entered
(`Attempt::in_arithmetic_default`): a default met inside the search is left
unsolved, and the tactic does without that atom.

That is a guard, not the fix. The tactics should carry the kernel term of
an atom (with its proof argument) rather than respell it, so no default is
met while they run; then the guard can go.

## Done when

`omega`/`bv_omega` build their atoms' hypotheses from kernel terms, and
`two_at_lets` checks with `in_arithmetic_default` removed.

## Log

- 2026-12-24: Closed: done. Atoms are kernel terms now, so a default can't start again inside omega's own search. crates/k1-omega/src/solver.rs and crates/k1-omega/src/replay.rs work on kernel terms and never elaborate source
