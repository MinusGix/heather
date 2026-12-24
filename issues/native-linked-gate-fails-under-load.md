---
title: native_linked's export gate fails under load: compiles killed with empty stderr
status: closed
labels: [native,testing]
area: infrastructure
created: 2026-11-26
updated: 2026-12-24
---

`crates/cli/tests/native_linked.rs`'s `linked_exports_are_what_the_compiler_emits` has failed under a full `scripts/test --pr` run three times on branch `claude/ownership-checker-sound` (eighth, ninth and tenth sessions) and passed when rerun alone.

## The tenth session's failure, as the test printed it

At c8847a0 (the tree was clean for the run; only `lib/lang/ownership/sound.hthr` was edited while it ran, which no compile here reads), `== suite: 4139 passed, 1 failed, 3 ignored ==`:

```
[done  291/300] crates/cli/tests/native_linked.rs: FAIL (exit=101, 1 failed) (376.93s, 545.1 CPU-s)
---- linked_exports_are_what_the_compiler_emits stdout ----
thread 'linked_exports_are_what_the_compiler_emits' (27744) panicked at crates/cli/tests/native_linked.rs:65:5:
compile-x86 lib/native/crypto/sha256_stream.hthr Sha256::finish:


compile-x86 lib/native/crypto/sha256_stream.hthr Sha256::update:

```

Both failed compiles have **empty stderr**: no rail message, no refusal. While this target ran, the session ran a capped `heather check` of `sound.hthr` beside the suite, and the harness reported that "the kernel killed at least one process for lack of memory" during it. The two compiles were most likely those processes: a kill by the kernel's OOM killer leaves no stderr, and the test prints only stderr.

## What the text says

Not a nondeterminism in the compiler: nothing was emitted that differed from the checked-in assembly; the processes died. It is the machine's shared memory limit, met because the suite's children and another heavy process ran at once.

## To do

- The test should print each failed compile's exit status (signal) beside its stderr, so a kill reads as a kill (`result.status` is in hand at `native_linked.rs:50`).
- Sessions: do not run a whole-file `heather check` beside the native gates (CLAUDE.md's rule to keep editing work light while the suite runs).

## Log

- 2026-11-26: The test now prints each failed compile's exit status beside its stderr (crates/cli/tests/native_linked.rs), so a kill at the shared memory limit reads as a signal. The run that showed it was not a clean one (an edited tree, a whole-file check beside the suite): suite runs are on a clean committed tree with nothing else heavy running.
- 2026-11-26: Reopened by the coordinating session. The exit-status fix (a5405d9) made the failure legible, and the next occurrence confirmed the cause without a second process beside it: on the eleventh soundness session's clean tree, with only the suite running, `Sha256::compress`'s compile was killed (`signal: 9`) and passed alone on the rerun. So the PR lane's own load is enough in a session container: the gate runs four compilers at once beside the library gate. The diagnosis is done; what is open is the cause. Candidates: the gate takes its width from the memory available rather than a constant four; the runner does not start the linked gate beside the library gate; a killed compile is retried once alone before the gate fails. The coordinating session's verification worktree has not shown it in over thirty runs, so the threshold is the container's memory.
- 2026-12-02: 2026-12-02: failed twice more under a plain `scripts/test` on branch `claude/festive-pasteur-9voa03` (`Sha256::compress`, signal 9, nothing else running beside the suite; 549 and 572 CPU-s for the target, against 545 above) and passed alone (`scripts/test -p heather-cli --test native_linked`, 103 s). The load from the suite alone is enough.
- 2026-12-12: During the self-lexer work on top of a90efc6fe, the linked export
  check hit a different limit twice. Compiling `cutsat_solve` reported
  `rail/memory` (exit 3) at `heather_owned_probe::oc_bundle` under the
  6 GiB address-space limit, including a standalone run without the daemon.
  The release compiler reproduced the checked-in assembly exactly.
  `HEATHER_NO_DAEMON=1 MIMALLOC_ARENA_RESERVE=65536 scripts/test --pr -p heather-cli --test native_linked`
  passed both tests under the same limit in 185 seconds. Smaller allocator
  reservations are worth testing on the runner before raising any limits.
  This observation does not explain earlier signal 9 exits.
- 2026-12-17: At 8a803fe10 a standalone release build of `cutsat_solve` without a cached certificate failed in `heather_owned_probe::oc_bundle` even with `HEATHER_NO_DAEMON=1 HEATHER_KERNEL_WORKERS=1 MIMALLOC_ARENA_RESERVE=65536`. With `--limits dev,cpu=900,memory=6G` the allocator requested 768 MiB at 5.3 GiB of address space. Master 505db5463 had also failed in this probe at 6 GiB, requesting 1.5 GiB with the default allocator settings. Raising only the release run's memory limit to 10 GiB produced a kernel-checked certificate and byte-identical assembly. Repeating it at 6 GiB with the same cache then passed. Reproduce with a fresh cache directory when testing allocator changes. A warm linked check can miss this peak.
- 2026-12-17: Isolated CutSat on Linux x86-64 in a local release process at 6 GiB. Each run used the same sources, stack budget and shared module images, with empty native answers and verdicts. The previous default allocator refused a 1,536 MiB allocation in `heather_owned_probe::oc_bundle` with 2,927 MiB peak resident. That binary passed with `MIMALLOC_ARENA_RESERVE=65536` at 6,103 MiB peak mapped and with `MIMALLOC_ARENA_RESERVE=0` at 5,591 MiB. Local GNU/Linux `native owned` now defaults to zero, respecting an explicit setting. It completed at 5,623 MiB mapped and 3,245 MiB resident, with a kernel-checked certificate and byte-identical assembly. The linked gate forces this cold compile under the child limits. The separate kills under concurrent load remain open.
- 2026-12-17: The untrusted evaluator now collects young allocations separately between
  full collections. Delayed expressions and closures whose bodies use no
  outer variables release their environments during collection. An isolated
  CutSat `oc_bundle` probe returned the same 572,944 numbers in the same
  1,226,277,254 evaluator steps. Instrumenting the arena lengths at each
  collection showed 99 full passes previously and 42 full plus 473 young
  passes with this change. The collector traced 170 million surviving thunk
  cells and 125 million environment cells across those passes, down from
  653 million and 524 million respectively. These counts exclude the old
  prefix retained in place and the final copy back from the young queue.

  The first two output cells force about 904 million steps. Inserting
  markers in the scratch probe put about 610 million of those in
  `oc_plan_parts`, including just 1.3 million to compute `any_guard`.
  Sampling there points to list append and NatMap updates. Reading the
  staged emission parts later takes another 164 million steps.

  A local Linux x86-64 dev build completed `cutsat_solve` with one kernel
  worker, the 6 GiB limit, warm module images accepted across builds and
  empty native-answer and proof stores. The process peaked at 3,315 MiB
  mapped and 1,688 MiB resident. The assembly matched the linked file and
  the kernel-checked certificate matched the previous export byte for byte.
  The concurrent linked gate remains a separate check.
- 2026-12-24: Closed: this can't come up any more. The test compared committed assembly with four compilers' output; both are gone. docs/native/compiler-design.md §12: the bytes are a value in Heather with a theorem, so no separate run of a compiler has to agree with a committed file; memory use of tests is bounded in scripts/run-test-binaries
