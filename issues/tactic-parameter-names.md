---
title: Tactic API: give a declaration's parameter names, so owned fn refusals name them
status: open
labels: [tactics,ownership,diagnostics]
area: tactics
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-01
---

A prefix generator reads a declaration through the tactic API, which gives
a declaration's parameter modes (`Modes`) and its returned view
(`ReturnView`), but no parameter names: `Open` of a binder names the local
by the hint the caller passes, since kernel binders are nameless.

So `owned fn`'s refusals (`lib/lang/ownership/checker_diag.hthr`) can only
number parameters: "writing `p1[1..3]` overlaps the live borrow `p1[0..2]`
… [pN is the N-th parameter]", where the source wrote `a`. The places,
fields, calls and borrows are named exactly; only the roots are positional.

Wanted: a `ParamNames(g)` request (or `Modes` answering `(name, mode)`
pairs), read off the declaration as `Modes` is, so `owned::refusal_msg`
passes the source names to `checker_diag::Names`. The lifted loop
`f#run`'s parameters are the captures and the loop's locals, whose names
the loop lowering knows too (`crates/elab/src/loops.rs`).
