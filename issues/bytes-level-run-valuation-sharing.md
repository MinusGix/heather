---
title: bytes_level::run re-evaluates each word at every read: a deep chain of settled operations is out of kernel fuel
status: closed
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

## Log

- 2026-12-03: Re-measured on current master: no longer exponential. `schedule_word` (one σ0/σ1 step) runs by `refl` in 44–66k steps, the whole schedule loop at ~28k steps a pass (linear in passes), and a loop-carried `a := a + a` at ~6k steps an iteration (linear). The kernel evaluator's memoized thunks share the valuation's reads. The exponential still seen with a straight-line chain of lets comes from the owned reflector inlining lets before `run` sees them ([[owned-reflector-let-sharing]]), not from `run`. Pinned by `schedule_runs` (18 words, 16 passes, the bytes level's answer against `Sha2::extend`'s) and `schedule_word_runs` in lib/_tests/lang/ownership/owned_bits_tests.hthr.
