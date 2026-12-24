---
title: "`HasDeriv(λ x => log(x), λ x => 1 / x, on = λ x => 0 < x)` needs three things from the elaborator"
status: open
labels: [elaboration,defaults,mathematics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Minus agreed to one notion of derivative with a domain, where the domain is the whole line if nothing is said ([[real-functions-and-derivatives]]):

```heather
theorem exp::deriv: HasDeriv(exp, exp)
theorem log::deriv: HasDeriv(λ x => log(x), λ x => 1 / x, on = λ x => 0 < x)
```

`log(x)` takes a proof of `0 < x`, so `f` isn't a function on `K`. It is one on the domain, and so is `p`:

```heather
struct HasDeriv<K: OrderedField>(on: K → Sort := λ _ => Unit, f, p: ∀ x: K, on(x) → K) { … }
```

## What works

A parameter can have a predicate as its default, in a `fn` and in a `struct`, and `on = λ x => 0 < x` gives another one:

```heather
fn Same<K: OrderedField>(f, p: K → K, on: K → Sort := λ _ => Unit) → Sort { ∀ x: K, on(x) → f(x) ≈ p(x) }
theorem whole<K: OrderedField>(f: K → K): Same(f, f) { … }
theorem part<K: OrderedField>(f: K → K): Same(f, f, on = λ x => 0 < x) { … }
```

A struct with a default asked for its type parameters too, `Same<K>(f, f)`. Since 2026-12-24 it doesn't.

## What is missing

1. **`on` has to come first,** since the types of `f` and `p` mention it. The call gives `f` and `p` by position and `on` by name, or not at all. Today the first value fills `on`, and
   `HasDeriv(f, p, on = …)` is refused as "duplicate argument". A parameter with a default that later parameters depend on could be given by its name only.
2. **`λ x => log(x)` where `∀ x: K, on(x) → K` is expected.** One has to write `λ x _ => log(x)` today. The lambda would get the proof as an argument without a name, and `positivity` finds it
   there. It should only be tried where the lambda doesn't fit as it is.
3. **`exp` where `∀ x: K, on(x) → K` is expected.** It would become `λ x _ => exp(x)`, by the same rule: what is left over are proofs that nobody uses.

With 2 and 3, a function that needs a proof can stand wherever one on a domain is expected, which `Continuous`, `Lipschitz` and integrals want as well.

Making `log` a function on all of `K` isn't a way out. Whether `0 < x` can't be decided on the reals, so there is no value to give elsewhere.

## Done when

The two theorems at the top check, and `Deriv`, `HasDeriv` and `DerivOn` in `lib/std/analysis` are one notion.
