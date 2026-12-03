---
title: compile-owned: the certificate of an I/O filter with a loop runs out of kernel fuel
status: open
labels: [ownership,native,certificate,kernel-fuel]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`heather compile-owned` certifies an I/O `owned fn` without a loop
(`echo_once` in examples/owned-native/filters.hthr: kernel-checked
`placed`, `lowered`, `bytes`, `runs`, `tracks`), but the filters that loop
(`cat`, `untab`, a few hundred bytes of code) are refused by the kernel at
`<p>_lowered` (then `<p>_lowers`, `<p>_bytes`): `OutOfFuel. the proof is
right, but checks only with up to 8 times the budget`. The same holds for
a library `refl` of `lowers(...)` (lib/_tests/lang/ownership/io_tests.hthr
states `cat_runs` but not `cat_lowers`). So today the filters are built
`--no-certify` (their bytes the untrusted evaluator's reading of the same
lowering), and crates/cli/tests/native_owned.rs runs them that way.

Tried: the certificate with the placement and the register plan stated as
literals (`<p>_ps()` a literal `List<Place>`, `import x86_64`) still runs
out at `lowered`: the lowering itself, recomputed in each `refl`, is past
one declaration's budget.

Wanted: a staged certificate: the placed program as a literal (proved
equal to `place_program`'s once), the plan as a literal, and the
lowering split by routine (one theorem per routine's code, then the
assembly of the pieces), so each `refl` stays in budget. Related:
[[compile-owned-end-to-end-certificate]], [[kernel-fuel-lowering-a-lender-and-a-loop]].
