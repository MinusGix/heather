---
title: The kernel reports Overflow when compiling the native block examples
status: closed
labels: [k1,kernel,testing]
area: kernel
milestone: [none]
created: 2026-12-31
updated: 2027-01-01
---

## 🔴 ALSO FAILING ON MASTER

On a clean checkout of `master` at `1ab363b1e600`, both selected tests failed (2 of 2). The same examples failed on `perf/100x-wave-a`. The [CLI run on master](https://github.com/MinusGix/heather/actions/runs/53068742953/job/164331010875) also reports these two failures.

```sh
scripts/test --release -p heather-k1-cli --test blocks -- a_block_lies_in_the_room_that_c_gives small_items_lie_packed_as_in_c
```

Checking the source succeeds. Building `square_through_block` from `squares_in_memory.hthr` or `through_8` from `bytes_in_memory.hthr` fails with `the kernel can't run the compiler on it (Overflow)` while generating code for a dependency. The failure occurs before the C harness can exercise the layout.

## 🔴 ALSO FAILING ON MASTER

On `master` at `1ab363b1e600` a smaller version of the loop search in `native/machine/order.hthr` failed for one of five lengths. Lists of length 4, 8, 12 and 16 passed. Length 18 exhausted the kernel budget. To repeat, check this file with `scripts/capped target/release/heather check --root lib`.

```hthr
import std::core;
import std::num::nat;
import std::data::list::list;
import std::data::list::mem;
import std::core::loop;

fn is_among(ns: List<ℕ>, s: ℕ) → Bool { ns.any(λ m => Nat::eq_bool(m, s)) }

fn leads(xs: List<ℕ>) → List<ℕ> → List<ℕ> {
    match xs {
        [] => λ known => known,
        [x, .._] with (rest) => λ known => {
            let now := rest(known);
            if [0].any(is_among(now)) { [x, ..now] } else { now }
        },
    }
}
theorem step4: is_among(leads([1,2,3,4])([5]), 1) = false { Refl() }
theorem step8: is_among(leads([1,2,3,4,5,6,7,8])([9]), 1) = false { Refl() }
theorem step12: is_among(leads([1,2,3,4,5,6,7,8,9,10,11,12])([13]), 1) = false { Refl() }
theorem step16: is_among(leads([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16])([17]), 1) = false { Refl() }
theorem step18: is_among(leads([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18])([19]), 1) = false { Refl() }
```

The test for membership inspects `now`. On a miss the whole arm is `now`, yet the VM evaluated the same call again, doubling the cost at each element. In a separate experiment giving the arm its argument by a helper function made `square_through_block` compile with the existing limit. The library source is unchanged.

## Done when

Both tests build their objects and pass with the existing limits. Identify which operation overflowed and add coverage for that operation.

## Resolution

The VM ran out of heap space during one reduction. On the squares example the heap reached 33,554,431 of 33,554,432 words before another allocation failed. Reclaiming unreachable values between instructions (`97962d55b`) brought one collection down from 25,165,827 words to 137,196. That change alone still ran out of fuel.

A call shared by a test and a whole nullary arm now occupies one slot (`6c203acce`). The example at length 16 went from 4,325,904 kernel steps to 1,634. Length 18 now checks in 1,816. [The VM tests](../crates/k1-arena/tests/vm.rs) cover this pattern, and [the collector tests](../crates/k1-arena/src/vm/collect.rs) exercise relocation during a reduction.

All three tests in `scripts/test --release -p heather-k1-cli --test blocks` built and ran the C harnesses on 2027-01-01. The examples and resource limits are unchanged.
