---
title: Small conveniences around `rewrite`
status: closed
labels: [frontend,ergonomics]
area: tactics
milestone: [tac-general]
created: 2026-10-21
updated: 2026-12-01
---

Three small items left from the first `rewrite` round
(`docs/tactics/equation-rewrite-design.md`):

1. **Closing by `refl`.** Lean's `rw` tries `rfl` after rewriting. Here the
   body is mandatory (`rewrite(p, refl)`), because with two arguments the last
   could be an equation or the body. A spelling that is not ambiguous —
   e.g. `rewrite(h₁, h₂, ..)` or a named `close :=` — would cover the
   congruence shape.
2. **A block statement.** `rewrite h₁, h₂;` inside a block, rewriting the
   rest of the block's expected type, reads like a tactic script and composes
   with `let`/`on`. New grammar (a contextual statement keyword), so it needs
   the `let-and-blocks` §5.2 rules and the editor inventory.
3. **`calc` steps.** `:= rewrite(h, refl)` in a calc step should already work
   (the step is a checking position); pin it with a test and use it in a
   library chain.

## Log

- 2026-12-01: All three items landed (docs/tactics/equation-rewrite-design.md §12): the block statement `rewrite h₁, …, hₙ;` (contextual, `Parser::at_rewrite_stmt`; tree-sitter `rewrite_statement`), closing by `refl` when it is the block's last statement (the empty rest is the empty block's speculative `refl`, so no ambiguous expression spelling was needed), and `:= rewrite(h, refl)` at a calc step pinned. Probes in lib/_tests/std/tactic/rewrite_statement_tests.hthr; adopted at kernel_reduction.hthr's congruences and sha256_schedule_tests.hthr.
