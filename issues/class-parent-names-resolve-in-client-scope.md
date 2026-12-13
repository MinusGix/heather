---
title: Resolve a class's parent names where the class was declared, not at the client
status: closed
labels: [traits,classes,modules,ergonomics]
area: language
milestone: [math-classes]
created: 2026-11-02
updated: 2026-12-13
---

A class's `extends` clause names its parents (and their index relations) by
the names in scope where the class is declared. A client that only imports the
class still has those names resolved in the client's own scope. If the client
does not also import the parent's module, the dictionary type cannot be
formed.

Seen twice in the math-classes rounds:

- `StrictOrder`/`PseudoOrder` gained a tagged `Preorder<A>(le)` parent
  (docs/library/strict-order-presentation-design.md §2.2). Every module that opens
  `section<A: PseudoOrder(…)>` or a class above it was then refused with
  "`Preorder` takes no type arguments (only a `fn` or `theorem` declared
  `Preorder<A, …>` does)", reported at the end of the module, once per
  declaration. Sixteen modules gained `import order;` to get past it.
- The ordered-algebra round: an instance head that names `RelId<Nat>` needs
  `import relation`, or parent lookup fails with "missing fields: rel_refl…"
  and the index is shown as `_`.

Every client of `ordered_field` already imports `relation_props` for the same
reason (`Equivalence`), which is why the rule went unnoticed.

## What is wanted

A class records its parents by resolved declaration, as an instance key's
carrier already is (docs/elaborator/instance-resolved-key-design.md). Then a client that
can see the class can form its dictionary without importing the parent's
module. Two things this must preserve: a client still needs an import to
*write* the parent's name itself, and module images and the cutoff key on the
resolved names (docs/infrastructure/module-interface-cutoff-design.md).

Until then, the error should at least name the class whose parent failed to
resolve, and the module to import. It should not read as a misuse of
`Preorder` at a span that points at nothing.

## What it assumes from elsewhere

- **[[module-reexports]]** owns re-exporting. Assumed here: only that an
  `export` is not the fix, because a class's parents are not part of what a
  client asked to see.

## Log

- 2026-11-04: 2026-11-04: Partly addressed by [[relation-indexed-algebra]]'s round, whose identity classes made every client of `algebra` hit this (their parents are `algebra_rel`'s). A class now records its parents by declaration key (`traits::qualified_parent`: the class name and every global in a computed index, `relation::RelId`); the dot sugars take a member's owner as a candidate when a nameable class reaches it (`declaring_classes`), build its goal by key, and the scope upcast keys goal and binder by the tag's declaration, not the bare name; the value-slot refusal names the nearest nameable descendant (`Semigroup<Bool>(Bool::and)` for `assoc`). The `order`-import symptom above was not re-tested against this, so the sixteen `import order;` lines stay until someone removes one and checks.
- 2026-11-05: gardener: cites a file it shares with [[class-default-operators]] (`docs/library/strict-order-presentation-design.md`); [[class-inherited-field-implementations]] (`docs/library/strict-order-presentation-design.md`); [[frontend-roadmap]] (`docs/elaborator/instance-resolved-key-design.md`).
- 2026-12-13: Resolved completely (`crates/elab/src/traits.rs`, `crates/elab/tests/class_parent_and_feature_imports.rs`): `elab_class` now qualifies free globals/types in `valparams`, own `fields`, and parent type/index arguments against the declaring module's scope; `elab_instance` uses the qualified ancestor key (`a.name`) in synthesized canonical-parent record literals, compares direct tagged parents before substituting concrete carriers (so `Nat`/composite carriers retain direct tagged dictionaries), and uses the qualified tag key (`tref.name`) in `shared_ancestor_agreements`. Clients importing only the child class can form `fn`, `section`, `instance`, and subclasses without importing the parent's module, while writing the parent's name directly stays refused. Verified on `section<A: PseudoOrder(≈, <, <=)>` and removed the dead `import order;` workaround from `lib/std/algebra/ordered_sign.hthr`.
