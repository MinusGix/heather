---
title: "owned: deeper template-level reflection checking for polymorphic `owned fn`s"
status: open
labels: [ownership,diagnostics,polymorphism,ergonomics]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-14
updated: 2026-12-14
---

Today, a polymorphic `owned fn` template gets two early checks at its definition
site:

1. `crates/elab/src/lifetimes.rs` checks surface borrowing, mutability, and
   aliasing rules.
2. `template_check_poly` in `lib/lang/ownership/owned.hthr` rejects concrete
   (non-dependent) closure parameters early.

However, most reflection-level restrictions — unsupported expression forms,
calls to non-reflectable recursive stdlib functions, unreflectable pattern
matches, or unsupported loop shapes — are **not** checked until a downstream
concrete `owned fn` instantiates the template. That produces confusing
instantiation-site errors that point at the 2-line wrapper instead of the
generic body (and lets broken library templates check green if untested).

## Wanted

A lightweight structural template validator run inside `owned` on polymorphic
`owned fn`s (without requiring concrete `WordRepr` / `TypeDesc` layouts):

- Walk the template body (and its lifted loops) with abstract placeholders for
  type parameters `T` and constraint dictionaries.
- Reject constructs that can *never* reflect for any concrete instantiation:
  - higher-order closures / returning functions,
  - unsupported match/inductive constructs on concrete non-packed types,
  - calls to concrete non-`owned`, non-builtin recursive functions,
  - unreflectable `while` / `for` shapes.
- Keep diagnostics pointing at the template's own declaration/expression while
  staying conservative (never falsely rejecting valid typeclass calls `T.op(...)`
  or `List<T>` operations).

## Related

- `lib/lang/ownership/owned.hthr` (`template_check_poly`, `is_poly_global`)
- `crates/elab/src/lifetimes.rs`
- `lib/_tests/lang/ownership/owned_poly_tests.hthr` (`bad_poly_closure`)
