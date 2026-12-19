---
title: An annotated bind does not check its computation at the carrier
status: closed
labels: [frontend,elaboration,inference]
area: language
created: 2026-12-19
updated: 2026-12-19
---

`let x: T <- e;` lowers to `Bind::seq(e, λ (#bind: T) => rest)`, and the
lowering's own comment says the annotation is there "so that `let x: T <- e;`
checks `e` at `M(T)`". It did not: the bound computation was elaborated
first, inferred at `?M(?A)`, and the annotation was only compared afterwards.
So a computation that only checks was refused even with the binder's type
written:

```heather
fn pick_bound(c: Bool, n: Nat) → Option<Nat> {
    let m: Nat <- if c { Pointed::ret(n) } else { Pointed::ret(0) };
    Pointed::ret(m + 1)
}
// error: `if` in inference position needs a motive: give the `if` an
//   expected result type, for example with an annotated `let`
```

The advice named the very form that was refused. Lean's `let x ← if … then
pure a else pure b` is common in the x86-64 model ([[rattle-x86-model-adoption]]):
119 binds of an `if` and one of a `match` across the model; `Insn/ReadWrite`'s
`locateWrapping` was the first refused.

Two things were missing, both in the read of the expected type ahead of an
argument (`propagate_expected`, `crates/elab/src/application.rs`):

1. A later argument that waits and is a λ with a written first binder type
   now says that type is its parameter's domain, as a later local's type
   already said its own. `Bind::seq`'s `A` is the annotation.
2. A result that is a slot applied to slots, the carrier's `?M(?B)`, is read
   off the expected type as its constructor and arguments (`Sem(Loc)` gives
   `?M := Sem`, `?B := Loc`), which is how the prelude defines the carrier
   (`crates/elab/src/prelude.hthr`). Before, only bare slots were read.

Both keep the read's existing terms: everything learned is kept only if the
domain is then solved and the result converts with the expected type;
otherwise every slot is as it was and the argument is inferred as before.
An unannotated `let x <- if …` with pure arms is still refused, with the same
advice, which is now true.

## Log

- 2026-12-19: Fixed: `propagate_expected` reads a waiting λ argument's written binder type as its parameter's domain, and a carrier's `?M(?B)` off the expected type, keeping what it learns only when the result then converts; lib/_tests/std/core/binding_statements_tests.hthr (`pick_bound`, `match_bound`, `condition_bound`).
