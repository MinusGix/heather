---
title: A self-call through a function field is refused after a match on the field's index
status: open
labels: [frontend,recursion,elaboration,inductives]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A self-call through a recursive function field is refused when a `match`
on the field's index stands between the field and the call. Each half is
accepted alone:

```
inductive Q { Num, Flag }
fn Q::Ans(q: Q) → Type { match q { Num => Nat, Flag => Bool } }
inductive T<A> { Ret(a: A), Ask(q: Q, k: Q::Ans(q) → T<A>) }

fn T::skip<A>(self t: T<A>) → T<A> {
    match t {
        Ret(a) => Ret(a),
        Ask(q, k) => match q { Num => T::skip(k(0)), Flag => T::skip(k(True)) },
    }
}
// error: recursive call to `skip` must descend: argument `t` has to be a
//        recursive field, or the function field applied to an argument,
//        bound by the enclosing `match`
```

`match q { Num => Some(k(0)), … }` (the refinement, no recursion) checks,
and `T::any(k(d(q)), d)` (recursion through `k`, no split) checks. The
result type does not matter: `Option<Bool>` and `T<A>` are refused the same
way.

This is the shape of every function in the x86-64 model
([[rattle-x86-model-adoption]]) that walks a program by looking at its
request: `Prog_Ask(q, k)` with `k: Req::Ans(q) → Prog<A>`, then a `match`
on the request to choose the answer to feed `k`. The copy holds back
`X86/Virt/Vmx/Refused.lean` (`readsFirst`) for it, and with it
`Virt/Vmx/GuestInsn`, the one module that imports it.

## Cause

The `match q` refines `k`, whose type mentions `q`: `k` is reverted into
the split's motive and the arm binds a copy at `Nat → T<A>`. The descent
check (`recursion.rs`, `fn_call`) recognizes a call through a function
field by comparing the application's head with the field's term, and the
copy is a different local, so it is not the field. Recognizing it is half
of the fix: the induction hypothesis for `k` is still at
`(y: Q::Ans(q)) → …`, with `q` unrefined, so it has to travel along the
split too, as a call's result already does
([[recursion-case-split-dependent-ih]], `Readings::coerce`).

## Acceptance

- `T::skip` above checks, and a `refl` through two `Ask`s computes.
- The importer's `Refused` module checks unchanged and joins the copy.
