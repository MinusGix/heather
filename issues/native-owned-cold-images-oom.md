---
title: native_owned children OOM when the ownership images are cold
status: open
labels: [testing,native,memory]
area: infrastructure
created: 2026-12-05
updated: 2026-12-05
---

A `native_owned.rs` child (`heather compile-owned`, run under the suite's
`ulimit -v 6291456`) whose semantic images are cold elaborates the whole
ownership/placement prefix itself, and that peaks past the rail. Measured
on 2026-12-05: `compile-owned examples/owned-native/arith.hthr buckets
--run …` with an empty `--cache-dir` peaks at about 6.8 GiB RSS on
origin/master's library (the same within noise on a branch adding
`Stmt::Cast`), against about 1.5 GiB with the images warm.

So a `scripts/test --pr` round that edits lib/lang/ownership/ can fail
`owned_div_rem_compile_certify_and_run` (or another native child) with
`memory allocation of N bytes failed` when the child gets to a changed
module before the gate has written its image (the shared
`cli_check_images` store). It passes on a rerun once the store is warm,
which reads as flakiness rather than a defect.

Possible fixes:
- order the native children after the gate's images are in place for
  their closure;
- give the children a wider address-space rail than the parent's;
- or bring cold elaboration of the placement prefix under 6 GiB.

## Related
- [[testing-architecture]]
- [[owned-div-rem-and-stack-arrays]]
