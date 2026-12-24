---
title: Write the operations of a class with fn
status: open
labels: [classes, syntax, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A class with operations reads best when they are written as functions. The parser takes that, and gives something else:

```heather
import std::core; import std::num; import std::data;
class D<A> { fn go(a: A, n: Nat) → Nat }
instance D<Bool> { go := 3 }        // checks: `go` is a Nat, and its parameters are gone
```

In an instance, `instance D<Nat> { fn go(a: Bool) → Nat { 3 } }` is a "type mismatch" for the same reason: the parameter is
dropped, and the body alone is taken as the field.

`go: A → Nat → Nat` in the class and `go := λ a n => 3` in the instance work.

## Wanted

- `fn go(a: A, n: Nat) → Nat;` in a class is the field `go: (a: A) → (n: Nat) → Nat`. The names stay, for named arguments
  and for goals.
- `fn go(a: Bool, n: Nat) → Nat { … }` in an instance gives that field. It can call itself, and may end by `decreases`. That
  also lets `Decide` for `<=` on `Nat` live in its instance ([[instance-owned-decision-procedures]]).
- `theorem zl(x: A): add(zero, x) = x;` in the same way for a law.
- Until then both are errors ([[forms-that-are-read-and-ignored]]).

Other things about classes that the old checker had, with how to write them today:

- `instance(n: Nat) D<B(n)>` says "explicit instance argument". `instance({ n: Nat }) D<B(n)>` works. The message should
  say so, or the first form should mean the second: 28 old files wrote it.
- `i: D<A> := infer` is `inst i: D<A>`.
- `class Mo<M: Type → Type>` works, with `(A: Type) → A → M(A)` for a field.
- `let instance i := …;`, an instance for one block, has no replacement. One passes it at the call: `g(i := D { d: 3 })`.

## Done when

The class above has a `go` with two parameters, and an instance of it can be written with `fn`.
