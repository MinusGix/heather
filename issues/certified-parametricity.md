---
title: "Theorems for free: prove what follows from a function's type"
status: open
labels: [metaprogramming,relations,proofs,design]
area: tactics
created: 2026-09-04
updated: 2026-12-24
---

A function that is written for every type can't look inside its values, and theorems follow from that alone. For
`fn f<A>(xs: List<A>) → List<A>` it follows that `f(map(xs, g)) = map(f(xs), g)`. The same holds for a program written against an interface: it
treats the world only through that interface. Wanted: a generator that proves such a theorem for a given function.

The old kernel let programs look at code, so this could hold only function by function. K1 can't look at code. The
theorem is still not in the language, so it has to be proved for each function, but fewer functions are refused.

## Three uses, in this order

1. A program against `Stdout<C>` is proved at a plain list of outputs, and the theorem moves to the real world. Minus asked for this
   on 2026-11-08 (`docs/language/effects-locality-design.md`, section 5.6). The shape is narrow: one type `C`, classes about it, state
   passed through, loops.
2. What a program can touch follows from the interfaces that it takes.
3. Laws of `map`, `filter` and sorting for every element type, and respecting `≈` ([[setoid-auto-lifting]]), which is a special case.

## Shape

`Parametric(f)` says: for types `A`, `B` and any relation between them that the class operations keep, related inputs give related
outputs. `Respectful` in `lib/std/core/relation/props.hthr` is the piece for functions. The proof follows the body of `f`. A function
with an assumption or an instance made elsewhere is refused, and the message names it.

Background: `docs/papers/proofs-for-free-bernardy-jansson-paterson-2012.pdf`.

The text before the move to K1: `git show legacy-final-2026-12:issues/certified-parametricity.md`.

## From merged issues

- [[carrier-parametricity]]: The first example is `greet`: its list of system calls at `Io`, read off its plain run. For a loop the results agree up to silent steps (`Eutt`).
