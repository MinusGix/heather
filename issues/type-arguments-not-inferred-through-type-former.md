---
title: A type's type arguments are not found from a value argument whose type applies a type former
status: open
labels: [frontend,elaboration,inference]
area: language
created: 2026-12-18
updated: 2026-12-18
---

A type with value parameters finds its type arguments from a value
argument's type only where the declared type is a bare type parameter, or
the domain of an arrow. Through any other type former they must be written.

```heather
record Wrap<A>(x: List<A>) { n: Nat }
fn w<A>(x: List<A>, r: Wrap(x)) → Nat { r.n }
```

```
error[elab/cannot-infer]: cannot infer the type argument `A` of `Wrap` here — no value argument's type determines it. Write it: `Wrap<…>(x)`
```

`r: Wrap<A>(x)` is accepted. The same refusal meets an `inductive` with a
value parameter, and a parameter whose type is a defined name for a type:

```heather
fn Lts(L: Type, S: Type) → Type<1> { S → L → S → Type }
record Run<L, S>(sys: Lts(L, S)) { state: Nat → S, label: Nat → L }
fn first<L, S>(sys: Lts(L, S), r: Run(sys)) → S { r.state(0) }
//                                ^ cannot infer the type argument `L` of `Run`
```

(`heather check --limits dev -L lib`, 2026-12-18.) The message says no
value argument's type determines the parameter; here one does, and names it.

This is the boundary [[exists-type-arg-not-inferred]] drew on purpose when
it closed: `match_targs` (`crates/elab/src/inductive.rs`) reads a solution
where the declared side is exactly a parameter and descends only through an
arrow's domain, "sized to the one library customer". This issue is a
customer for the next step: descend through an applied type former whose
arguments are type parameters (`List<A>` against `List<Nat>`), and through
a defined name applied to them when the actual type is spelled with the
same name (`Lts(L, S)` against `Lts(Label, State)`), still first-order and
one-sided.

## Why it matters

Rattle's x86-64 model ([[rattle-x86-model-adoption]]) states its properties
over transition systems: `Lts.Reachable sys s t`, `Lts.Run sys`, and the
refinement statements built on them. In the copy each such use writes the
label and state types again, `Reachable<L, S>(sys, s, t)`
(`lib/x86/base/lts.hthr`, marked), and at the model's own systems those
types are long.

## Acceptance

- The two examples above are accepted without written type arguments, and
  the type found is the one the written form gives (pinned by passing one
  where the other is expected).
- A parameter that no argument's type mentions is still refused by name.
- The marked sites in `lib/x86/base/lts.hthr` drop `<L, S>`.

## Log

- 2026-12-18: Filed while copying `X86/Base` for [[rattle-x86-model-adoption]]; that issue is degraded by this one. The spelling the copy uses instead is marked in `lib/x86/base` with a `// workaround:` line naming this issue.
