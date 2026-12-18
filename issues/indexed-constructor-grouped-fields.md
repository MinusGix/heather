---
title: An indexed family's constructor with grouped fields is refused once the family is used later
status: open
labels: [frontend,elaboration,inductives]
area: language
created: 2026-12-18
updated: 2026-12-18
---

An indexed family whose constructor groups two fields under one type is
accepted while nothing uses it, and refused, at the constructor, once a
later declaration in the module mentions the family.

```
fn Lts(Label, State: Type) → Type<1> { State → Label → State → Type }

inductive Reachable<L, S>(sys: Lts(L, S), s: S): (u: S) → Type {
    Start: Reachable<L, S>(sys, s, s),
    Step(t, u: S, l: L, before: Reachable<L, S>(sys, s, t), step: sys(t, l, u)): Reachable<L, S>(sys, s, u),
}

fn Always<L, S>(sys: Lts(L, S), s: S, P: S → Type) → Type { (x: S) → Reachable<L, S>(sys, s, x) → P(x) }
```

```
error[resolve/unbound]: unknown type `t`
  --> 5:10
```

Without `Always` the file checks. With the fields written apart,
`Step(t: S, u: S, l: L, …)`, it checks with `Always` too. The run is plain
`heather check`; the cache is not involved.

So the constructor's field list is read by two routes that disagree about
`t, u: S`: the one the declaration takes alone groups the binder, and the
one a later use reaches reads `t` as the type of an unnamed field. The
error is reported at the declaration, far from the use that caused it.

Found 2026-12-18 in `lib/x86/base/lts.hthr`, the copy of the transition
systems of Rattle's x86-64 model ([[rattle-x86-model-adoption]]), which
writes its constructor fields apart under a
`// workaround: [[indexed-constructor-grouped-fields]]` marker.

Related: [[indexed-families]].
