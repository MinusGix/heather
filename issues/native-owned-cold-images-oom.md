---
title: native_owned children OOM when the ownership images are cold
status: closed
labels: [testing,native,memory]
area: infrastructure
created: 2026-12-05
updated: 2026-12-24
---

A `native_owned.rs` child (`heather compile-owned`, run under the suite's
`ulimit -v 6291456`) whose semantic images are cold elaborates the whole
ownership/placement prefix itself, and that peaks past the rail. Measured
on 2026-12-05: `compile-owned examples/owned-native/arith.hthr buckets
--run …` with an empty `--cache-dir` peaks at about 6.8 GiB RSS on
origin/master's library (the same within noise on a branch adding
`Stmt::Cast`), against about 1.5 GiB with the images warm.

In a `scripts/test --pr` round that edited lib/lang/ownership/,
`owned_div_rem_compile_certify_and_run` failed this way (`memory allocation
of N bytes failed`, 397 s into the test). That happened even though
native_owned waits for the library gate (`PREREQUISITES`,
scripts/run-test-targets.mjs), which builds lib/lang/ownership into the
shared store first. So some part of arith.hthr's closure was still cold for
the child, or keyed differently from the gate's images. Which part is not
yet known. A rerun with the store warm passed, so it reads as flakiness.

To find out: run the child with `HEATHER_READ_TRACE` / `--timings` right
after a gate run on an ownership edit and see which modules it elaborates.
Then either have the gate build them or give the child a wider rail.

## Related
- [[testing-architecture]]
- [[owned-div-rem-and-stack-arrays]]

## Log

- 2026-12-18: 2026-12-18 on master fc19428 (focused `scripts/test -p heather-cli --test native_owned`, 4 cores): in two of five runs a child failed with no diagnostic at all. Its stderr held only the rename note, and stdout stopped before the `certificate:` line. The failing children were `owned_bit_counts_compile_certify_and_run` (`first_zero_byte`, then `ones_total`), and once `owned_calls_with_stack_arguments` (`relay_nine`). The same children certify in about 5 s alone with the store warm, and the next two full runs were green. The first failure came on a store whose kernel had changed ("this run is a full check"). An empty stderr means a signal: the suite's `ulimit -t 300` (SIGXCPU) or the OOM killer, not the allocator message above. `compiled_in` now prints the child's exit status, so the next occurrence names the signal.
- 2026-12-18: 2026-12-18: `--build-jobs` / `--unbuilt` build nothing on closures holding the ordered_field-linarith tactic cycle, which leaves warm-ups empty: [[build-planner-tactic-cycle]].
- 2026-12-24: Closed: this can't come up any more. It was the old ownership checker's library loaded by one process under 6 GiB. docs/language/ownership-k1-design.md replaces that library; crates/k1-modules/src/schedule.rs: the library is checked by threads of one process and modules are loaded by need (crates/k1-modules/README.md)
