---
title: Record composition: `record R extends P, Q { … }` (flattened, with sub-record projection)
status: closed
labels: [frontend,syntax,records,design,ergonomics]
area: language
milestone: [lang-proof-modularity]
created: 2026-12-01
updated: 2026-12-01
---

Large invariant and state records (`InvAt`, `CSt`, `MachineState`) want to be
assembled from sub-records (`EnvShape`, `HeapFrame`, `ObjMap`, `ViewInv`)
without `inv.heap.h_frame` chains. The design is settled in
`docs/language/surface-records.md` §6.4: **`extends` flattens, as a `class`
does** (`docs/language/classes/traits-layer1-design.md` §3), with a generated
sub-record projection and `as tag` as the opt-in forwarded form.

## Scope

- Parse `record R<…>(…) extends P<…>(…), Q(…) as q { … }` (the class head's
  grammar), carried on `InductiveDecl` (and its image encoding).
- Flatten: each untagged parent's already flattened fields, in order, ahead
  of the child's own; a shared ancestor once; two unrelated parents with one
  field name refused naming both. A tagged parent is one field `q: Q(…)`.
- Instantiate a parent's fields at the written arguments. Classes restrict
  `extends` arguments to the child's own parameters so this is a renaming
  (traits-layer1 §7.2); records are value-parameterized (`InvAt(p: Prog)`),
  so the same restriction (arguments are the child's own type and value
  parameters) is the first slice, and the general substituting walk is the
  residue classes already record.
- Generate `R::P(r) -> P(…)` for every untagged ancestor:
  `P { f: r.f, … }`, so `r.P().f ≡ r.f` by β/Σ-β and lemmas about `P`
  apply. Tests: that conversion by `refl` at a neutral `r`, a dependent own
  field mentioning a parent field, a diamond, the collision refusal, `..` and
  punning patterns over inherited fields, and `with` on an inherited field.

## Why a separate round

`issues/record-composition-and-partial-patterns.md` landed the pattern half
(`..`, braced punning patterns, punning literals and updates) and settled this
design; the implementation touches the record declaration path, the module
image's `InductiveDecl` encoding and namespace member generation, which is a
round of its own.

## What it assumes from elsewhere

- **[[surface-records]]** owns the record lowering this flattens into.
- **[[record-in-type-namespace]]** owns `R::P` as a type-namespaced member.

## Log

- 2026-12-01: LANDED (2ff683995, tree-sitter d3f4a4d78): `record R<A>(v) extends P, Q<A>(v), S as s { … }` flattens parents' fields ahead of the record's own (shared ancestor once; same name from two declarations, a redeclared inherited field, one ancestor at two instantiations, and computed/composite parent arguments refused by name), `as tag` is one real field, and `fn R::P(self r)` is generated for every untagged ancestor (transitive included) so `r.P().f` is `r.f` by refl and lemmas about `P` apply. `Inductive` carries `ancestors`/`field_owner`; module image bumped (0x29 / interface 0x23). A parent from another module has its field types re-qualified to its own scope. Tests: lib/_tests/lang/record_extends_tests.hthr, record_extends_client_tests.hthr. No library invariant converted: no `InvAt`-style composed record exists in lib/ yet. Remainder (computed arguments, inherited `Pos` facts, namespaced records, an exact scope walk) split to [[record-extends-residue]].
