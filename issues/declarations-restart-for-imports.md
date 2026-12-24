---
title: A declaration starts again when it needs an import that isn't loaded
status: open
labels: [elaborator,modules,performance]
area: language
created: 2026-12-23
updated: 2026-12-23
---

Imports are loaded on demand. When elaboration meets a name whose import isn't loaded (`Demand::want` in
`crates/elab-v2-arena/src/hydration.rs`), the declaration fails, the import is loaded, and the declaration starts
again from the beginning. One that finds its imports one after another starts many times.

This is 6% of the time for declarations in std (1,245 starts) and 3% in x86 (1,691), measured on 2026-12-23. It is
the largest part of the work that is done again, and it grows with what a declaration mentions.

It matters most after an edit, when few modules are checked and little is loaded yet. After one new function in
`std/analysis/calculus/derivative.hthr`, 29% of the time for declarations went to starts that were thrown away, against
3% in a cold check of std and x86 together (both with the starts for tactics,
[[proofs-with-tactics-start-twice]]). One thread started `Deriv::mul` six times, and the fifth start had done nine
tenths of the work when it was given up. `scripts/perf` reports this share as "started again".

The errors of such starts are misleading in `scripts/perf why`: they say "fuel" or "unknown observation or method",
since the elaborator goes on for a while after it has asked.

It also seems to be why the elaborator's steps for a declaration aren't always the same in two runs: 6 of 29,128 in std
and x86 differed, by a few percent. How often a declaration starts depends on what its thread had loaded before.

Ways out, the first being the simplest:

- Load what the source mentions by name before the start. Names are known from the syntax. Instances, and what
  unfolding reaches, aren't.
- Load an import where it is needed and go on. The elaborator only has shared access to the module at that point.
- Stop at the first request, so that a start that is lost costs less. It goes on today to collect more requests,
  so this needs measuring.

On 2026-12-24, 1 of 24 caches of std, x86 and native, each filled from empty, differed from the others in its files. That run had loaded
one import more. So comparing caches needs more than one run of each side. [[kernel-takes-over-what-it-checked]]
would make an import cheaper, but not a start.
