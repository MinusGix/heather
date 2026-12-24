---
title: Writing declarations takes exponential time if two modules have the same large term
status: closed
labels: [kernel,perf]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

`wire::encode` finds a term that it has written before in a map from `Expr` to its number. `Expr` compares two terms by their hash, and then part by part
(`crates/k1/src/expr.rs`, `PartialEq for Expr`). Two equal terms from different modules share nothing with each other, so the comparison visits them as trees. If each has a lot of sharing inside, as the
code from `by read` has, that doesn't end.

**To see it.** `lib/native/examples/loops.hthr` has a loop with `xs[i] * BitVec::udiv(a, b)`. This file has the same one:

```heather
import std::word;
import native::native;
import native::forms;
import native::examples::loops;

fn scaled(xs: List<u64>, n, a, b: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut s: u64 = 0;
    for i in n { s := s + xs[i] * BitVec::udiv(a, b); }
    s
}
fn scaled::native → native::native::Native(scaled) { by read }

namespace Native { fn three → Nat { 1 * 3 } }
```

`heather check` takes less than a second. `target/release/examples/print … Native::three` had not ended after 60 s of CPU time, and was still in `Expr::eq` below `wire::encode`. Without the import of `loops` it
takes seconds. `heather build` isn't affected, since it doesn't write the linked declarations. Everything else that calls `encode` on them is: the independent replay (`crates/k1-cli/src/check.rs`) and `k1-arena`'s tools.

**What to do.** Number the terms from the bottom up: the key of a node is its tag with the numbers of its parts, and a second map from the address to the number saves visiting a shared part twice. Then no two
terms are ever compared as trees, and the bytes stay the same.

**Since the optimizer's branch, the library has such terms itself:** `scaled` and `scaled_hashes` in `lib/native/examples/loops.hthr`. So `heather check --out` on `lib/native/entry.hthr` doesn't end there. No test does that.

## Log

- 2026-12-24: Repaired this way in `crates/k1/src/wire.rs`. The bytes for all of `lib/std` (19,378 declarations) are the same as before. `lib/std`, `lib/x86`, `lib/native` and `lib/k1` can be written as one
  file now, 70 MB for 38,988 declarations, which hadn't ended after 17 minutes. The test is `wire_writes_equal_terms_from_two_places`.
