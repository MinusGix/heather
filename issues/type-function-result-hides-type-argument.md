---
title: A type argument is not inferred through a result type written with a type-level function
status: open
labels: [frontend,elaboration,unification]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A type argument is not inferred from the expected type when the
function's result type is written through a type-level function:

```
fn Alias(P: Type) → Type { List<P> }
fn plainA<P>(n: Nat) → Alias(P) { Nil }
fn takesA(xs: List<Nat>) → Nat { 0 }
theorem t4(): takesA(plainA(3)) = 0 { refl }
// error[elab/cannot-infer]: cannot infer the type argument `P` of `plainA`
//   here — no argument's type mentions it
```

With the result written `List<P>` it checks, and so does
`lenA<Nat>(wrapA(3))` where the expected type is itself `Alias(Nat)`. The
unifier meets `Alias(?P) =?= List<Nat>` and does not unfold `Alias` to
solve `?P`. With a class bound on `P` (`fn wrapA<P: DecEq>`) the call is
refused at the bound instead: the goal `DecEq<P>` still mentions an
implicit that could not be inferred.

Met in the x86-64 model ([[rattle-x86-model-adoption]]):
`Theory/Ex86.lean`'s `ex86Memory (p : P) : MemorySystem P` where
`MemorySystem P` is a type-level alias, used at a place whose expected
type is the alias's unfolding. Lean solves `P` by unfolding. The importer
writes the type argument the Lean elaborator found (`ex86Memory<P>(p)`),
marked with this issue's slug, wherever a call's result type goes through
a definition, or the expected and found heads differ.

## Acceptance

- `t4` checks, and `t3` (`wrapA` with the bound) too.
- An alias whose unfolding does not determine the argument (a constant
  function, `fn K(P: Type) → Type { Nat }`) is still refused with the
  unsolved-variable message.
