---
title: A call runs out of fuel when its type is known, and is fine when it isn't
status: open
labels: [bug,elaborator,performance]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

In `bench/programs/matmul/matmul.hthr`, this is checked in a moment:

```heather
theorem matmul_32::right(to, a, b: Rows<u32, 32, 32>): (matmul_32(to, a, b)).matrix ≈ a.matrix.mul(b.matrix) {
    have filled := Rows::fill_rule(matmul_32::loop(a, b, a.full, b.full), Refl(), a.matrix.mul(b.matrix), place_32, matmul_32::entry(a, b), Buffer::mk(to.items, to.full));
    filled
}
```

Without the `have`, with the call alone as the proof, it says "elaboration exceeded its limit (fuel)". So it is harder to check the call when its type is known than to find the type and compare.
`rw(matmul_32);` before the call doesn't help.

**Cause.** Not known. I suspect that the goal is compared with the conclusion of `fill_rule` before the arguments say what the loop is, and that both sides are then opened all the way, with
the sizes 32 and 1024 as numbers. A smaller example, with a theorem about `Rows` and no loop, is fine either way.

## Done when

The call alone is a proof.
