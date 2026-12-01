---
title: Record `extends`: computed parent arguments, inherited `Pos` facts, namespaced records
status: open
labels: [frontend,records,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-01
updated: 2026-12-01
---

Split from [[record-extends]], which landed the first slice of
`docs/language/surface-records.md` §6.4. What it left:

- **Computed and composite parent arguments.** `extends Bounded(n + 1)` and
  `extends Pair<Nat>` are refused: instantiating a parent is a rename onto
  the child's own parameters, as for classes (traits-layer1 §7.2). The
  general case needs a capture-avoiding substitution of an expression for a
  parent parameter into the parent's field types, which may bind the
  substituted expression's free names (an inherited field name, a binder).
  The class side records the same residue.
- **Inherited `Pos<A>` facts.** A parent field written `den: Pos<A>` comes
  with an evidence rule `P::den_positive` over `P`; the flattened child
  inherits `den` and its fact field, but no `R::den_positive`, so `0 < r.den`
  is not found by search (it is at `r.P().den`). Generating the child's rule
  beside its projection would close it.
- **`extends` on a record in a type's namespace** (`record T::R extends …`)
  is refused: `T::R::P` would be a member of a member. Choosing a name for
  those projections (or lifting the qualifier rule) lifts it.
- **Cross-module scope walk.** A parent's field types are re-qualified when
  read from another module, by a walk over type heads and expression
  variables; a name inside a binder annotation nested in an expression is
  not visited. Moving the walk onto a total surface traversal (or giving
  inherited fields their declaring scope) would make it exact.
