---
title: Two native reader diagnostics no longer identify the expected source
status: open
labels: [k1,native,reader,diagnostics]
area: heather-in-heather
created: 2026-12-29
updated: 2026-12-29
---

## 🔴 ALSO FAILING ON MASTER

On a clean checkout of `8f47c229e31014e7cb79ef444e9b673fa21b0dc3`,
`scripts/test -p heather-k1-cli --test native_read` gave 7 passed and 2 failed.
The same two failures occurred while testing the C examples. The cases are
in [native_read.rs](../crates/k1-cli/tests/native_read.rs).

* `a_block_is_used_up_by_a_change`, line 458. The third block example
  copies a block from outside a loop and writes to the copy on each
  iteration. We expect the error to explain that at `t.get(0`. Instead
  we see `K1 rejected declaration` on the header of `f`. The native
  declaration then goes unchecked. Find out why the definition is
  rejected before it reaches the reader.
* `long_functions_are_read`, line 417. The 600-term case does report
  the depth limit. The message names `f::native#proof/right`, where the
  test and [[native-reader-long-functions]] expect `f::native`. It also
  reports that a second check on one thread found no error. Compare the
  two checks and the mapping of generated names to the original function.

Keep both negative controls. Both need an actionable source location
and an explanation of why the operation or generated term is refused.
