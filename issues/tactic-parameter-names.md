---
title: Tactic API: give a declaration's parameter names, so owned fn refusals name them
status: closed
labels: [tactics,ownership,diagnostics]
area: tactics
milestone: [nh-ownership]
created: 2026-12-01
updated: 2026-12-02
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

## Log

- 2026-12-02: Fixed. `ParamNames(g)` (`tactic::param_names`, `Checked<List<String>>`) answers each parameter of `g`'s table by its declared name, in `Modes`' order and refused where `Modes` is (`Host::param_table`, shared by both). The names are the table's `ParamMeta::name`, already in the module image, so an imported declaration answers the same; a lifted loop's table is its captures' and locals' names as written (`sum_by::step` is `k, t, x`), with nothing loop-specific in `loops.rs`. `owned::refusal_msg` takes the names (`owned::declared_labels`, looked up at the faulting function, the function or its loop) and falls back to `pN` only where the table and the signature differ in length: "writing `a[1..3]` overlaps the live borrow `a[0..2]`", "calling `bad_mark::run`: cannot write `text`" (13 expectations in `surface_tests`/`owned_customers_tests` updated). Probes: `lib/_tests/std/tactic/decl_info_source_tests.hthr` and, through the image under `--cache`, `decl_info_import_tests.hthr` (with the refusal).
