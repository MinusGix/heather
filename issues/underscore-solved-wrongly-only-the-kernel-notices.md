---
title: A `_` is solved wrongly, and only the kernel notices, without a place
status: open
labels: [elaborator, diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

In `lib/native/owning/proofs/things_go_on.hthr`, `goes_since` has an arm for `repeat` that calls `first_since` with five arguments written out: `outs`, `ts`, the code, the function `used` and the step. With `_` for these five

```heather
repeat(outs, ts, us, start_, body_) with (body) => first_since(k, a, C, D, _, _, _, _, _, |ls, now, d, is, e, h, r, go| { … }),
```

each part elaborates, and then the kernel refuses the whole theorem:

```
things_go_on.hthr:219:13: error: type mismatch
            theorem goes_since(C: Heap_code, …): Goes_since(C, G, mine, D, k, a, outs, ts, c) {
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

The arms for `set`, `branch`, `block` and `call` have the same call with the same five `_` and are fine.

**What is wrong:** either the elaborator should find the same terms as I wrote, or it should refuse its own solution where it is made. And the message says neither which arm it is nor what the two types are. I found the arm by replacing the others with holes, one after another. See also [the place of such an error](default-kernel-failure-reported-at-declaration.md).
