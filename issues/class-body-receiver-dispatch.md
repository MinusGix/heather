---
title: Receiver dot-calls inside `class` bodies fail when instantiated at concrete carriers
status: closed
labels: [frontend,elaboration,traits,ergonomics]
area: language
code: crates/elab/src/dispatch/member.rs:200 @ c4af5d6
created: 2026-12-07
updated: 2026-12-07
---

Inside a `class` declaration (including `class FitsNat<N> extends ToNat<N>`),
inherited and earlier own fields are flattened into the record constructor's
field telescope and bound as plain locals in `field_scope_cx`
(`crates/elab/src/inductive.rs`).

When a later field writes a receiver dot-call like `x.to_nat()` (or
`a.add_fit(b, ok).to_nat()` or `a.eq_bit(b)`):

- At an abstract type variable `N` with no matching instance in scope,
  `class_dispatch` finds no hits and falls through to the local field `to_nat`.
- When the class is instantiated at a concrete carrier (`FitsNat<Nat>`,
  `FitsNat<BitVec(w)>`) — or at a generic carrier with an instance in scope —
  `member_head` (if the carrier has a type-owned member with the same name,
  e.g. `BitVec::eq_bit`) and `Receivers::class_dispatch` (which finds the
  registered parent instance `ToNat<Nat>` / `ToNat<BitVec(w)>`) both race the
  local field binder and reject the call as ambiguous between the external
  member/instance and the local name `to_nat` in scope on its own.

Because a record/class field telescope is parametric in its carrier, a dot-call
`x.f(…)` whose `f` is an earlier field of the enclosing record/class whose first
parameter type matches `x`'s type must resolve directly to that field binder
without racing external type-owned members or registered class instances.

## Done when

- `x.to_nat()`, `of_nat(n, ok).to_nat()`, `a.le(b)`, `a.add_fit(b, ok).to_nat()`,
  and similar dot-calls inside `class` bodies elaborate cleanly at both abstract
  type parameters and concrete carriers (including carriers with same-named
  type-owned members and registered parent/own class instances).
- Focused elaborator tests cover own fields, inherited fields, concrete carrier
  instantiations, and non-matching receiver types (which still dispatch
  normally).

## Log

- **2026-12-07**: Recorded earlier named fields of the enclosing `record`/`class`
  telescope in `Cx::record_fields` (`crates/elab/src/context.rs`,
  `crates/elab/src/inductive.rs`) and resolved matching receiver dot-calls
  `x.f(…)` directly to the field binder in `Members::resolve_dot`
  (`crates/elab/src/dispatch/member.rs`) before consulting `member_head` or
  `class_dispatch`. Added tests in `crates/elab/tests/traits_receiver.rs`.

