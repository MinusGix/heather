---
title: Offer structured fixes for manual list construction
status: closed
labels: [frontend,lint,ergonomics]
area: language
created: 2026-08-30
updated: 2026-12-24
---

`manual-list-construction` detects a finite `Cons(…, …Nil)` spine and suggests
`[…]`, but the warning carries only text. Offer a structured source edit for
the finite spine when it can be rewritten without losing comments or changing
the formatting ownership of nested expressions.

## Acceptance

- The fix rewrites only a semantically resolved canonical List spine.
- Element source text is preserved exactly where practical.
- Comments between constructors, commas, and the final `Nil` are either
  preserved at a defined location or cause the fix to be withheld.
- Parenthesization remains correct for every element expression.
- Recursive/open-tail construction and patterns offer no fix.

## What it assumes from elsewhere

- **[[list-literal-syntax]]** owns literal syntax and lint detection. Assumed
  here: only that the warning identifies one outer finite spine.
- **[[canonical-list-literal-identity]]** owns which List declaration receives
  the lint. Assumed here: only its semantic identity result.

## Log

- 2026-08-30: Filed from the generic collection-literal follow-up review.
- 2026-12-08: Attached exact `[…]` `LintFix` edits to `ManualListConstruction` in checking position (`crates/elab/src/constructor.rs`, `crates/elab/src/lint.rs::complete_list_fix`), preserving parenthesized element source text via token-level `call_arg_spans` and withholding the fix in inferring position or when comments appear outside element expressions. Pinned in `warnings::manual_list_construction_emits_fix_only_in_checking_position_and_without_comments`.
- 2026-12-24: Closed: merged into [[lint-roadmap]]. A fix for `Cons(1, Cons(2, Nil))` is in its table.
