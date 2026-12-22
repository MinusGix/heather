---
title: `decreases` fails on a function with a type parameter
status: open
labels: [elaborator,recursion]
created: 2026-12-22
updated: 2026-12-22
---

A measure on a function with a type parameter is refused:

    fn in_pairs<A>(x: List<A>) → List<Pair<A, A>> decreases List::length(x) {
        match x { Cons(a, Cons(b, rest)) => Cons(MkPair(a, b), in_pairs(rest)), _ => Nil }
    }

The error is a type mismatch, `expected: Sort`, `found: List(A)`: the generated helper seems to
get the arguments without the type parameter in front. With `Nat` in place of `A` it works.

This function no longer needs a measure, since recursion on a part of a part is accepted. Others
still would.
