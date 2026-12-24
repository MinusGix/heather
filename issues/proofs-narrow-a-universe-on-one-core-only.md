---
title: A module is checked twice if a proof narrows a universe of its statement
status: closed
labels: [modules,performance]
area: language
created: 2026-12-24
updated: 2026-12-24
---

When some processor cores are idle, a module of `lib/` is checked by several at once: each elaborates every statement, but only its own share of the proofs. If two of them find different statements, one core checks
the whole module again. That happens to `std::data::tree::fenwick`, on every edit: 0.43 s of 0.81 s on four cores. `heather check --timings` now has a line for it (`check again on one core std::data::tree::fenwick, in all`).

**Cause.** `sum_after` and `sum_before` have `<A: AddCommMonoid>`, whose universe the statement leaves open. Their proof goes by `Nat::strong_induction(P: ℕ → Sort, …)`, and there `P` is an equation in `A`, in the lowest
universe. So the proof puts `A` into the lowest universe too, and whoever leaves the proof out finds a more general statement. `infers_universe` in `crates/k1-modules/src/lib.rs` is there for this and has the proof read by
all cores, but it only knows parameters without a bound (`<A>`), and not those with a class (`<A: AddCommMonoid>`).

Nothing wrong is accepted: the disagreement is noticed, and the second check settles it. It was the only such module in `lib/std`, `lib/x86` and `lib/native` on 2026-12-24.

## Two ways

- `strong_induction` takes its claim in any universe (`P: ℕ → Sort u`, as `measure_induction` would have to as well). Then the proof fixes nothing, and the two theorems hold for more types.
- `infers_universe` knows parameters with a class, too. Then more proofs are read by every core, which costs all modules with classes something. Measure before choosing this.

[[import-fails-if-a-proof-fixes-a-universe]] was the same cause with a worse end.

## Done when

An edit of `lib/std/data/tree/fenwick.hthr` has no line `check again on one core` in `--timings`.

## Log

- 2026-12-24: Repaired the first way: `measure_induction`, `strong_induction` and `by_halves` take a claim in any universe. An edit of each module of std, native and x86, once, found two more, `std::world::linux` (about ten theorems by `insist_rule`) and `std::world::lines` (`Read::induct`), which were newer than the count above. There the classes now say that a file or a source is in the lowest universe (`class Send<F: Type>`), so nothing is left open. The second way wasn't taken: each core would wait for every theorem over a class, and modules of algebra would lose their parallel check on every edit. An induction principle whose claim is `→ Sort` can bring this back; `--timings` names the module.
