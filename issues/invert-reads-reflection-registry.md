---
title: `invert`: read guard leaves through the Reflection registry, and the rest of round 2
status: closed
labels: [tactics,elaborator,ergonomics]
area: tactics
milestone: [lang-proof-modularity,tac-general]
created: 2026-12-01
updated: 2026-12-01
---

`invert h;` (docs/tactics/goal-combinators.md, `invert h`;
[[invert-monadic-bool-pipelines]]) reads a guard leaf `f(x̄) = True` through
a lemma found by *name*, `f_reflects`, while `by reflect(h)`
(lib/std/tactic/reflect.hthr, [[reflects-tactic-registration]]) reads the
`Reflection` registry. The two should agree: a test registered with
`ReflectsBy(name_of(f), name_of(P), k, name_of(lemma))` under any lemma name
is read by `reflect` and not by `invert`.

## What is left after the first round

- **Leaves from the registry.** The step is Rust and the registry is
  Heather values (`registered(Reflection)`); reading it from the step needs
  either the step to evaluate the registered values' strings, or a host
  request the step can ask. Until then a test whose lemma is not `f_reflects`
  is left as a guard.
- **Tests with type parameters.** A leaf's argument count is read off the
  written spine, so `f<A>(x)` counts its type argument and is not read.
- **`Result` chains.** `Result::and_then` has no split lemma yet; add
  `Result::and_then_split` beside it (a one-line rule).
- **Leaves under binders.** `all_bit` true leaves `∀ a, Mem(a, xs) → p(a) =
  True`; `invert` does not read `p(a)` under the binder (`by reflect(h)`
  does, through the simplifier).
- **Guard parts through definitions.** A guard taken out of the hypothesis
  is split only by its written connective (so `facts.reads(…) = True` is
  kept); a user wanting a part's definition unfolded has no spelling for it.

## Done when

`invert` reads leaves through `registered(Reflection)` (the name rule kept
as the fallback, or dropped), with a probe of a test registered under a
lemma not named `f_reflects`, and `Result::and_then` chains split.

## Log

- 2026-12-01: Built (2026-12-01): `invert` reads a guard leaf through the `Reflection` registry first (crates/elab/src/hypothesis_invert.rs `registered`: each value registered at `Reflection` that the block's module sees is unfolded and read back as its constructor call, then parsed; `ReflectsBy`/`ReflectsEq` read by `reflects_true_split_k`/`reflects_false_split_k`, `ReflectsLaws` by the new `iff_true_split_k`), then `f_reflects` by name where `Reflection` is not in scope. A test with type parameters is read (the name rule tries arities 1 and 2 as well as the spine's). `Result::and_then_split` (result.hthr) splits `Result` chains. Guards under `all_bit`/`any_bit`'s λ are read as `∀ a, Mem(a, xs) → P(a)` / `¬P(a)` by `List::all_bit_true_by`/`any_bit_false_by`, the reflection built as `λ x => L(…)` from the λ's body (or the test's own lemma). Probes in lib/_tests/std/tactic/invert_tests.hthr: `registered_small` (lemma not named `f_reflects`), `registered_tiny` (a `ReflectsLaws` law), `nonempty_and` (type parameter), `twice_ok` (`Result` chain), `every_read`/`none_read`/`every_small` (under the binder). Left, small: a `ReflectsLaws` law read at `= False`; tests of more than two arguments; guards under binders other than `all_bit`/`any_bit`'s.
