---
title: Plain loops that don't get lanes yet
status: open
labels: [native,performance]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

With `import native::vectors;` a plain loop does several places in a round ([the design](../docs/native/compiler-design.md#7-reading-a-function), at "A plain loop can get the vector registers"). These loops stay as they are, and could do better.

**1. A loop that counts with a word.** It is the most usual one, and here the report says nothing at all:

```heather
fn dot(m: u64, xs, ys: List<u32>, p: m.toNat() <= len(xs), q: m.toNat() <= len(ys)) → u32 {
    let mut t = 0;
    for i in m { t := t + (xs[i] ⊕ ys[i]); }
    t
}
```

- It is `Loop::count_by(BitVec::op_count(), m, body)`, and `Native::count_in_lanes` is about `Loop::count(m, one)`. So it needs an equation of its own, with `λ i s h => body(ofNat(i), s, …)` as `one`. For that, two loops whose bodies agree at each place have to be equal.
- `xs[i]` is then `xs[(ofNat(i)).toNat()]`, and `Block` knows only `xs[i]`. A class `Place(m, j)` that says "`j(i)` is `i` for each `i < m`" would do, with one instance for `i` and one for `toNat(ofNat(i))`.

**2. Totals that are wider than what they add,** such as `total + x.resize(64)`. The instances are found. The compiler has no `resize` on lanes, so the reader takes the step back and the report says so. The count comes from the total, and four lanes of 64 bits need four words of 32 or four bytes. Sixteen registers for a `u8` in 32 lanes would be too many: whoever adds the operation should look at that, too.

**3. `*` on words of 32 bits** in `total + k * x`. SSE2 has it for 16 bits only. It can be made of two multiplications of every other word, and three shuffles.

**4. A buffer that is longer than the count.** `for i in m { out[i] := …; }` is found for `Buffer(A, m)`, and not for `Buffer(A, k)` with `m <= k`.

**5. Neighbours that are added up first,** `Loop::each_in_groups`. It has the same loop on its left as a plain total, so something has to choose between the two.

## Done when

`dot` above and `total + x.resize(64)` have two loops in their code, with theorems in [plain_loops.hthr](../lib/native/examples/plain_loops.hthr). In the [race](../bench/README.md), `sum`, `dot` and `count_bits` are written as plain loops and are no slower than those with `Lanes::` in the source.
