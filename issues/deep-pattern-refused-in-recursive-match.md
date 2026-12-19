---
title: A deep pattern is refused in a recursive function's match even in an arm with no recursive call
status: open
labels: [frontend,elaboration,patterns,recursion]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A pattern that looks inside a constructor's field is refused in the match
a recursive function descends by, when the recursive call is under a λ:

```
inductive Exit { Raise(e: Nat), Stop }
inductive Prog<A> { Ret(a: A), Halt(x: Exit), Ask(q: Nat, k: Nat → Prog<A>) }
fn Prog::attempt<A>(self t: Prog<A>) → Prog<Or<Nat, A>> {
    match t {
        Ret(a) => Ret(Inr(a)),
        Halt(Raise(e)) => Ret(Inl(e)),
        Halt(x) => Halt(x),
        Ask(q, k) => Ask(q, λ a => Prog::attempt(k(a))),
    }
}
```

```
error[elab/unclassified]: a deep pattern is not available in this `match`: it descends
on `t`, a parameter of `attempt`, so its arm binders are what the termination guard
matches a recursive call's argument against
```

Written with the inner pattern as a match of its own it is accepted:

```
        Halt(x) => match x {
            Raise(e) => Ret(Inl(e)),
            _ => Halt(x),
        },
```

The deep pattern is in an arm that makes no recursive call, so the guard
has nothing to lose by it. (A deep pattern in a function that recurses by
a dot call on a constructor's own field, `Node(Leaf(n), _) => n` beside
`Node(l, _) => l.leftmost()`, is accepted.)

## Why it matters

Rattle's x86-64 model ([[rattle-x86-model-adoption]]) writes an
instruction's meaning as a tree of requests (`Prog`), and the functions
that walk the tree (`attempt`, `toOption`, the interpreter) pick out one
kind of exit with a deep pattern in just this way.

## Until then

The importer prints the inner pattern as a nested match in recursive
functions, rows taken in Lean's order (`flat_arms` in
`scripts/lean-import/translate.py`), under
`// workaround: [[deep-pattern-refused-in-recursive-match]]`.
