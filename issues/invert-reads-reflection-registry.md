---
title: `invert`: read guard leaves through the Reflection registry, and the rest of round 2
status: open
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
