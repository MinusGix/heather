---
title: Pointed::ret in a block argument cannot find its carrier when the call's type is not asked for
status: open
labels: [elaboration,unifier,classes,monads]
area: language
created: 2026-12-19
updated: 2026-12-19
---

`Pointed::ret` in a block that is the argument of a generic call cannot
find its carrier when the call's own type is not asked for:

```
import option;
fn twice<A>(m: Option<A>) → Option<A> { let _ <- m; m }
fn open<A>(m: Option<A>) → Option<A> {
    let v <- twice({
        let a <- m;
        Pointed::ret(Pair(a, 0))
    });
    Pointed::ret(v.fst)
}
```

```
error[elab/unclassified]: the goal of `d` (`Pointed<M>`) needs the type constructor `M`,
which this call does not determine: … Here the argument is checked against `k`'s type in
`Bind::seq`, and that type still mentions the implicit `B`, which nothing in the call
determines …
```

`twice`'s result is bound by name, so nothing says what `A` is, and the
block is checked against `Option<?A>`. The carrier is in plain sight
twice over: the head of that expected type is `Option` whatever `?A` is,
and the block's first statement binds `m: Option<A>`. With the call in
tail position (its type then comes from the function's result) the same
block is accepted, and so is `Pointed::ret(Pair(a, 0), M := Option)`.

The same happens at a carrier that is a function's value
(`fn St(A: Type) → Type { Nat → Pair<A, Nat> }` with `Bind<St>` and
`Pointed<St>` instances).

## Why it matters

In Rattle's x86-64 model ([[rattle-x86-model-adoption]]) a computation
handed to a combinator is the usual way to scope an effect:
`match ← attempt (do return (← m, ← regs)) with …`.

## What is wanted

Either would do, and both are natural:

1. an expected type with an unknown argument still gives its head, so
   `M` is read off `Option<?A>`;
2. a block's carrier is that of the first action it binds, when nothing
   outside gives one.

## Until then

The importer writes `M := <carrier>` on a `Pointed::ret` in a `do` block
that is a term (an argument, a λ's body), though not in one that is a
match arm, under
`// workaround: [[carrier-not-read-from-open-expected-type]]`.
