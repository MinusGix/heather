# Classes, Instances, Dispatch, and Designations

Last updated: **2026-12-05**.

A cohesive overview of Heather's typeclass, operator, and receiver-dispatch
system, tying together the individual layer specs in this folder.

---

## 1. Core Model (Two Layers)

- **Layer 1 — Declarations (`traits-layer1-design.md`, `obligation-records-design.md`):**
  A `class C<A> { ... }` lowers to an ordinary record type (carrying operations
  and law fields), with optional parent classes (`extends`). An `instance`
  declaration builds a record value and registers it in the instance table.
  Obligation records support inline proof obligations and hole reporting.
- **Layer 2 — Resolution & `:= infer` (`traits-layer2-design.md`):**
  Class parameters are ordinary implicit/default parameters resolved by the
  instance resolver (`:= infer`). Resolution supports:
  - **Value-generic instances** (`value-generic-instances-design.md`): e.g.
    `instance(n, m: Nat) Decide<Le(n, m)>`.
  - **Higher-kinded & non-head carriers** (`higher-kinded-classes-design.md`,
    `lambda-carrier-instances-design.md`, `decidable-equation-carrier-design.md`):
    instances keyed by type constructors, lambdas, or equations `a = b`.
  - **Zero-cost named upcasts** (`traits-named-upcast-design.md`,
    `traits-owner-dispatch-design.md`): dispatched projections read directly
    through parent classes without materializing intermediate upcast records.

---

## 2. Operation-Indexed Classes & Operator Designations

Heather avoids wrapper-type proliferation (`AddMonoid` vs `MulMonoid`) by
indexing algebraic classes directly by the operation:
- **Operation-indexed classes (`operation-indexed-classes-design.md`):**
  `class Monoid<A>(op: A → A → A)` lets one carrier `Nat` have both
  `Monoid<Nat>(+)` and `Monoid<Nat>(*)` simultaneously.
- **Designations (`operators-onto-classes-design.md`, `bare-symbol-checking-carrier-design.md`):**
  `designation + at Nat := Nat::add` binds surface operator symbols (`+`, `*`,
  `<`, `<=`, `/`, `%`, …) to concrete functions or class projections per
  carrier. A bare operator symbol resolves from the expected domain's carrier
  in checking position.

---

## 3. Dot / Receiver Dispatch & Type Projections

- **Value receiver dispatch (`traits-receiver-dispatch-design.md`, `receiver-member-resolution-design.md`):**
  `x.foo(y)` resolves cleanly from `x`'s head type owner (e.g. `List::map`,
  `Option::map`, `Result::map`) or through an in-scope class instance, without
  needing full bidirectional inference first.
  *(Historical fix folded from `imported-receiver-dispatch-design.md@794b47cf8`:
  when multiple imported modules export `map`, the bare-name ambiguity must not
  be misread as "unshadowed" and fall through to the builtin vector `map`.)*
- **Type-level dot projection (`traits-type-projection-design.md`):**
  `A.unit`, `G.plus(x, y)`, `Nat.zero` project class/owner members directly off
  a type or dictionary expression.

---

## 4. `Decide` and Reflection Registries

- **`Decide<P>` (`decide-class-design.md`):** standard class carrying
  `P ∨ ¬P`, powering `decide`, `if` over decidable propositions, and
  reflection-through-instances (`docs/tactics/reflection-through-decide-instances-design.md`).
- **Typed value registries (`docs/metaprogramming/registered-values-design.md`):**
  `register def x: T = e;` and `registered(T)` let libraries register tactic
  rules (`MonoEntry`, `FrameRule`, `GrindRule`, `LensRule`, `RuleEntry`) beside
  their types without editing tactics or compilers.
