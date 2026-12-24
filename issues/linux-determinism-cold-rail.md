---
title: linux_determinism dies at the 300 CPU-s rail when it builds the read-loop images itself
status: closed
labels: [testing,performance]
area: infrastructure
created: 2026-11-20
updated: 2026-12-24
---

In a plain `scripts/test` after a compiler edit, `crates/elab/tests/linux_determinism.rs`
is SIGKILLed at the 300 CPU-s rail whenever it is among the first targets to
start: it then checks the read-loop fixture's library modules from source
(`support/read_loop.rs`, `checker()`) before its own work. Started late, after
another target stored those images, it passes (163 CPU-s in one 2026-11-19 run).

Measured 2026-11-20 on a 4-CPU cloud box, the target alone at width one, cold
then warm:

| compiler | cold | warm |
|---|---|---|
| aab9058b3 (before #817) | killed at the rail | 219 user-s |
| 821beb336 (master) | killed at the rail | about 225 user-s |
| §3.8 branch (written paths) | not measured | 219 user-s |

So nothing recent regressed it: warm it already uses about three quarters of
the rail, and cold it is past it. Where the warm time goes: `determinism_refusals`
re-elaborates the whole of `x86_64_step_forms` for each of nine mutants (a
fresh-name `heather check` of that module over warm imports is about 30 s), and
then `linux_x86_64_determinism` for three more.

Same shape as [[linux-wp-cold-rail]], fixed there by cheaper proofs. Levers, unexamined: elaborate each mutant only up to the declaration the
mutation lands in plus the one that must refuse (`--only`'s replayed prefix,
`docs/infrastructure/check-only-design.md`); put the mutants in `lib/_tests` as
`// expect-error:` declarations over small fixtures, where the gate's images
make them cheap; or have the suite's warmup build the read-loop images before
the targets that need them start.

## Log

- 2026-11-20: Filed from the written-paths round (thread "Smooth the first hour
  of writing a runtime fn"), whose plain suite was otherwise green.
- 2026-11-20: 2026-11-20: A run killed at the rail stores no images, so re-running the target alone stays cold and dies again. Workaround: run `linux_wp_count` (same fixture, passes cold) first; `linux_determinism` then passes. Seen on the umbrellas branch over master 5b7c4ec71.
- 2026-12-01: 2026-12-01: Seen again in `scripts/test --pr` right after a `list.hthr` edit (stale images, killed at 295 CPU-s, the rest of the suite 3510 passed / 0 failed); passes when re-run alone. Its warm cost has also grown over one day's merges: 163 CPU-s (master morning) → 210 → 212 → 272 (after the derive generators made `utf8`/`rat`/`sint` import `derive`, widening the prefix's closure). At 272 of 300 a warm run is near the rail too; the closure growth is worth measuring (`issues/derive-for-core-types.md` may move the imports).
- 2026-12-04: Another shape of failure seen once (2026-12-04, `scripts/test --pr` at
  d2c3d52, unrelated branch touching only `crates/linked`/`crates/cli`):
  `refuses_syscall_elsewhere` panicked with `syscall_elsewhere: ()`, i.e. the
  mutated `x86_64_step_forms` was *accepted* rather than refused. Re-run alone
  (`scripts/test --pr -p heather-elab --test linux_determinism`) all 13 pass.
  Suspect the shared decl-cache / verdict store under the full suite's
  concurrency vouching for the unmutated declaration; not investigated.
- 2026-12-24: Closed: this can't come up any more. The test and the library loading that killed it are deleted. scripts/test: 1800 s of CPU per process and the library checked first into one cache; what a program may see of Linux is docs/native/compiler-design.md §14
