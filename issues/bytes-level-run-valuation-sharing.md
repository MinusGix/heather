---
title: bytes_level::run re-evaluates each word at every read: a deep chain of settled operations is out of kernel fuel
status: open
labels: [native,performance,kernel-eval]
area: heather-in-heather
created: 2026-12-03
updated: 2026-12-03
---

`bytes_level::run` keeps each id's word as `Valuation::set(values, id,
λ w => …)`: a function of the width over the ids the node reads
(`Node::value`, function_ir_eval.hthr). A read of an id evaluates that
function, which reads its operands' functions, and so on back to the last
load or constant. Nothing caches a computed word, so a deep chain of
operations on one pass is evaluated again at every read of every id above
it, and a `refl` over a run pays for that.

Found writing SHA-256's message schedule as an `owned fn`
(`lib/_tests/lang/ownership/owned_bits_tests.hthr`, [[ownership-bitwise-shift-prims]]):

- each σ function alone (three rotations, a shift, two xors, each settled
  to 32 bits by two `Resize`s) runs by `refl`;
- `schedule_word` (four loads, both σs, three adds) runs out of kernel fuel
  by `refl` on the bytes level, though it is placed and lowered by `refl`
  and `compile-owned` runs it natively; so does one pass of the loop
  `schedule`.

The width-indexed value is what lets a node be read at a narrow width (a
`Resize` reads its source at `from`), so the fix is not simply to store a
64-bit word. Candidates: store `λ w => BitVec::ofNat(v.toNat())` for a
`v` computed once at the widest width a later node can ask (`values(64,
…)` determines every narrower read); or a `let` in `Node::step` the kernel
shares; or a proof route for runs that does not evaluate (a generic lemma
instantiated per program, docs/proof-patterns.md, "never run a loop at a
constant fuel by conversion").

Expected cost shape after a fix: linear in the instructions run, as the
untrusted evaluator (`crates/run`) already is (`heather eval` answers the
same runs at once).
