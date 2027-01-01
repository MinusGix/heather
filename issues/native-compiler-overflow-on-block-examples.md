---
title: The kernel reports Overflow when compiling the native block examples
status: open
labels: [k1,kernel,testing]
area: kernel
milestone: [none]
created: 2026-12-31
updated: 2026-12-31
---

## 🔴 ALSO FAILING ON MASTER

On a clean checkout of `master` at `1ab363b1e600`, both selected tests failed (2 of 2). The same examples failed on `perf/100x-wave-a`. The [CLI run on master](https://github.com/MinusGix/heather/actions/runs/53068742953/job/164331010875) also reports these two failures.

```sh
scripts/test --release -p heather-k1-cli --test blocks -- a_block_lies_in_the_room_that_c_gives small_items_lie_packed_as_in_c
```

Checking the source succeeds. Building `square_through_block` from `squares_in_memory.hthr` or `through_8` from `bytes_in_memory.hthr` fails with `the kernel can't run the compiler on it (Overflow)` while generating code for a dependency. The failure occurs before the C harness can exercise the layout.

## Done when

Both tests build their objects and pass with the existing limits. Identify which operation overflowed and add coverage for that operation.
