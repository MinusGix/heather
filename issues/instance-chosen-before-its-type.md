---
title: An instance is chosen before its type is known, and kept when the type is another one
status: closed
labels: [elaboration,typeclasses,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-30
---

```heather
import std::num::rat::field;
import std::num::creal::field;
import std::algebra::bound;

theorem bounded<K: OrderedField>({ a, u: K }, ha: a ≈ 0): |a * u| <= 0 { by linarith((by ring(ha): a * u ≈ 0)) }

theorem works(u: Rat): |(0: Rat) * u| <= 0 { bounded(u = u, same_refl(_)) }

theorem fails(u: Rat): |(0: Rat) * u| <= 0 { bounded(same_refl(_)) }
// error: type mismatch
```

The error covers the whole theorem, so it comes from the kernel: the finished term is
wrong. Without the second import, which brings `OrderedField<CReal>`, both are fine. So the
instance of the real numbers seems to be chosen while `K` is still a hole, and stays when `K`
becomes `Rat`. Naming any one argument gives `K` early enough.

It also makes the result depend on files that aren't imported. When a check starts over with
all imports ([[wrong-error-from-an-import]]), `lib/std/num/rat/round.hthr` failed this way,
though it doesn't import the real numbers.

Wish: a hole for an instance waits until the type it is for is known, or the choice is undone.

In the library, `lib/std/num/rat/round.hthr` and
`lib/std/analysis/functions/rounded_series.hthr` name an argument for this reason.

## Log

- 2026-12-25: The same with a class about two lists, in `lib/std/data/list/index.hthr` ([design](../docs/library/index-design.md)). `Index::followed` says what is at `i.follow()` in a later list `ys`, and its instance says how `ys` came out of `xs`:

  ```heather
  theorem a(xs: List<ℕ>, i: Index(xs)): (xs ++ [3])[(i.follow(): Index(xs ++ [3]))] = xs[i] { Index::followed(i) }
  // error: type mismatch. found: xs[Index::follow<Nat, xs, xs>(i)] == …
  theorem b(xs: List<ℕ>, i: Index(xs)): (xs ++ [3])[(i.follow(): Index(xs ++ [3]))] = xs[i] { Index::followed(i, ys := xs ++ [3]) }
  ```

  `ys` is a hole when the instance is looked for. The first one that fits is `Index::Follows(xs, xs)`, so `ys` becomes `xs`, and the goal is compared too late. A second try starts from the goal (`retry_forward`). It does find `ys = xs ++ [3]`, and then fails with a
  mismatch of its own, which I haven't followed further. If the call leaves an explicit argument out, the second try doesn't look at the goal at all: `call` in `crates/elab-v2-arena/src/surface.rs` returns before `aim_at`.

## What was done

- `surface.rs::call_with` now breaks instead of returning early on partial applications so `aim_at` still runs.
- `instance.rs`: `next_known` prioritizes completely settled goals (`is_settled`) before partially known ones; `set_aside` defers non-`finds_rest` goals with open non-instance arguments; `structure_from` infers types from any neutral/stuck class observation (not only flex heads) and guards against open relation types; `resolve` flushes `found` whenever any remaining goal has unsolved holes and formats delayed unification mismatches via `mismatch_at`.
- `calls.rs` (`settle`, `claimed`, `same_observation`) now includes `family.indices` when indexing observation targets of indexed classes, and `solve/unify.rs::compare_heads` defers equations when `whnf` exposes a class observation waiting on an unresolved instance meta (making `Index::followed(i)` work without `ys := ...`).
- Removed the named-argument workarounds in `lib/std/analysis/functions/rounded_series.hthr` and `lib/std/num/rat/round.hthr`, and added regression tests in `crates/k1-cli/tests/instances.rs`.

