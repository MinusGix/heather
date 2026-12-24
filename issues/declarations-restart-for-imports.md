---
title: A declaration starts again when it needs an import that isn't loaded
status: open
labels: [elaborator,modules,performance]
area: language
created: 2026-12-23
updated: 2026-12-24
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

## Log

- 2026-12-24: The first way out is built (`Index::likely` in `crates/k1-modules/src/lazy.rs`). A name is loaded at once if its last
  part and the namespace before it are both in the text, in any place: `K.mul_le(h)` and `K: OrderedRing` bring
  `OrderedRing::mul_le`. So are the names that `omega`, `ground` and `bv_decide` always look up, and the registered theorems of
  `omega`.

  | from an empty cache | lost starts | their steps | CPU time, four pairs of runs |
  |---|---:|---:|---:|
  | std | 963 → 279 | 19.8M → 3.9M | 37.8 → 34.2 s |
  | x86 | 452 → 72 | 10.4M → 0.7M | 77.0 → 76.9 s |
  | native | 1631 → 60 | 10.6M → 0.2M | 41.1 → 39.5 s |

  Checking `std/analysis/calculus/ftc.hthr` again after an edit takes 28% less time, and `native/machine/finished.hthr` 9%. Modules load 4%
  more imports than before, so a change to one of those checks a module again that doesn't need it. The declarations in
  all 1,075 modules are the same as before, byte by byte.

  Left are instances, methods of a type that the text doesn't name, and declarations that need `omega` without naming a tactic. The
  misleading errors in `scripts/perf why` and the steps that differ between runs are still there, but rarer.
