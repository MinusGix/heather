---
title: A member named `X::refl` shadows built-in `refl` with no escape spelling
status: closed
labels: [elaborator,frontend,diagnostics,ergonomics]
area: language
created: 2026-12-01
updated: 2026-12-01
---

Inside a member `theorem X::refl(...)`, the bare name `refl` is treated as the
member's self-reference (`crates/elab/src/checking.rs:712`,
`crates/elab/src/inference.rs:1745` check `self.shadowed(cx, "refl")` and
re-route `ExprKind::Refl` to `ExprKind::Var("refl")`).

Unlike [[self-reference-hides-same-named-global]]—where a shadowed top-level
declaration can still be reached via `<module>::name` (`prelude::cong`)—the
built-in equality proof `refl` has no module-qualified escape spelling, so a
theorem named `X::refl` cannot write `refl` in its own body at all.

Found writing ownership placement proofs (`lib/lang/ownership/`).

## Wanted

Either:
- Do not let a member's self-reference shadow built-in `ExprKind::Refl` (only
  local binders shadow `refl`, or require `X::refl` for recursive calls when
  the base name is `refl`), **or**
- Provide and diagnose a qualified escape spelling (e.g. `prelude::refl` or
  `Id::refl`) in `self_call_noted`.

Pin with a test in `lib/_tests/lang/self_reference_tests.hthr`.

## Log

- 2026-12-01: Fixed: built-in `refl` is shadowed only by a local, an alias, a global named `refl`, or a non-member declaration named `refl` (`Elaborator::refl_shadowed`); a member `X::refl` recurses as `X::refl`. Pinned in `lib/_tests/lang/self_reference_tests.hthr`.
