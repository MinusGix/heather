---
title: A nested bind inside an ascription or a record update is left unlowered
status: closed
labels: [frontend,parser]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A nested bind inside a type ascription or a record update was never lowered:

```heather
fn f(c: Option<Bool>) → Option<Nat> {
    let m <- (if <- c { Pointed::ret(1) } else { Pointed::ret(2) }: Option<Nat>);
    Some(m)
}
// error: unbound name ` bind`
fn g(p: Pair<Nat, Nat>, x: Option<Nat>) → Option<Pair<Nat, Nat>> {
    Some(p with { fst = <- x })
}
```

The bind lowering's walk over expression children
(`crates/syntax/src/try_lower.rs`, `children`/`visit`) had no arm for
`Ascribe` or `RecordUpdate`, so it did not see the marker inside them, and
the parser's private `\0bind` name reached the resolver, which printed it as
` bind`. The same walk serves postfix `?` and the imperative lowerings, which
missed the same two forms.

Met while copying the x86-64 model ([[rattle-x86-model-adoption]]), trying
`(if <- c { … } else { … }: Sem(T))` as a way to give a bound `if` its type.
Both forms are now walked and lowered in written order like a call's
arguments; tests in `lib/_tests/std/core/binding_statements_tests.hthr`.

## Log

- 2026-12-19: Fixed: the bind lowering walks into ascriptions and record updates (`crates/syntax/src/try_lower.rs`); lib/_tests/std/core/binding_statements_tests.hthr (`ascribed_bind`, `updated_bind`).
