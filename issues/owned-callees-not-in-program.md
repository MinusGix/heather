---
title: owned fn: a called owned fn's body is not in the program, so helpers do not place
status: open
labels: [ownership,native]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

An `owned fn` that calls another `owned fn` (a helper: `tabs_to_spaces(&mut
buf, k)` from `untab`) reflects the call as `Stmt::Call` to a callee unit
whose body is not in the program (`Unit(sig, None, …)`, published as
`Ret([])`). Checking accepts it against the callee's signature, but
placement refuses the program (a callee outside the fragment), so
`compile-owned` cannot build a program from helpers. The I/O filters
(examples/owned-native/filters.hthr) are written as one function each for
that reason.

Wanted: the program includes each called `owned fn`'s reflected body (its
own program, renumbered), so helpers compile. Related:
[[owned-io-wc-c]] (a decimal speller wants helpers).
