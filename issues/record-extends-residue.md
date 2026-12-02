---
title: Record `extends`: computed parent arguments, inherited `Pos` facts, namespaced records
status: closed
labels: [frontend,records,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-01
updated: 2026-12-02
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

## Log

- 2026-12-02: LANDED, all four items (docs/language/surface-records.md §6.4 "As landed"; tests lib/_tests/lang/record_extends_tests.hthr and record_extends_client_tests.hthr).
  - Computed and composite arguments: instantiating a parent is a substitution through `traits::Ren`, the walk a class's computed index already used (one shared substitution, not a second one). The walk now knows its binders (function types, lambdas, lets, match arms, `on` arms, and the caller's Σ-spine fields via `Ren::bind`): a binder shadows the parameter it names, and an argument a binder would capture is recorded and refused by name. Decision: refuse rather than alpha-rename the binder — a function type's binder name is visible (named arguments) and a refusal names the fix; no probe wanted the rename. The capture check also fires on renames (`C(k) extends Under(k)` was silently captured before) and on the class side (a class whose computed index or renamed index meets a parent field's binder). A field inherited from an earlier parent that would capture a later parent's free name is refused too. An argument's names must be R's parameters or globals in scope (refused by name otherwise). Class `extends` at a composite *type* argument stays refused: that is traits-layer1 §7.2's layer-1 decision (instances' ancestor lists are positional), not this residue.
  - Inherited `Pos<A>` rules: R declares `R::f_positive` for each parent `Pos` field (detected as field `f`, then `f_pos`, with `P::f_positive` declared), so search finds `0 < r.den` at R and transitively; a parameter no field mentions is refused, as the parser does.
  - `record T::R extends …`: the refusal is lifted. A generated name `T::R::P` whose prefix names a record attaches to `T::R` (the owner rule in `declarations.rs`), so `s.P()` resolves through the receiver.
  - Scope walk: free names are read by the same binder-aware walk (`traits::free_names_of_ty`), so a name in a lambda's binder annotation or a record literal is re-qualified, and qualification happens in the same pass as instantiation (an argument, written in the child's scope, is never re-qualified). Match-arm constructor names resolve by the scrutinee's type and are left as written.
