# Editor support — work log

Branch: `editor-support` (worktree `/home/minus/Kairos/Code/heather-editor`, merged `origin/master`).

## Done

- **Step 0 (`9282f29e8`):** Finalized design in `docs/infrastructure/editor-design.md`.
- **Step 1 (`64d1caa87`):** `heather lsp` supervisor/worker, unsaved overlays, declaration-by-declaration error recovery, `format_on_demand`, `heather check` vs `heather lsp` agreement tests, Zed extension shim updated.
- **Step 2 (`538c49d17`):** Cooperative cancellation (`heather_k1::cancel` in `Fuel::charge`, `Levels::charge`, `sat::solve_until`), incremental `EditorSession` (`PinnedUpstream`, `DemandProbe`, `Module::copy` checkpoints, polymorphic statement-hash proof-only short-circuit), randomized edit-vs-fresh fuzz test, latency table in design doc.
- **Step 3 (Goals and types at the cursor):**
  - Added on-demand info tree in `crates/elab-v2-arena/src/info.rs` (`InfoKind::{Expected, Inferred, Scope}`, `InfoItem`, `goal_at`, `type_at`), wired minimally into `check_at`, `infer_open`, `block.rs` (`statements`, `after_fact`), `lend.rs` (`check_body`), and `undoing` (rollback), plus `format_context_entries` shared with `tactics.rs`. Off by default (`record_info: false`), zero cost in `heather check` and normal diagnostic checks.
  - Added `EditorSession::info_at` in `crates/k1-modules/src/editor.rs` which re-elaborates only the single declaration at the cursor from its preceding `Module::copy` checkpoint with `record_info = true` (harvesting on both success and failure) and caches the result until that declaration changes.
  - Added `crates/k1-lsp/src/hover.rs` implementing `textDocument/hover` (expression type + leading `//` doc comment from current or imported file + `**Goal**` block in proofs + resolved path on `import` lines) and `heather/goal` (`{ goal, context, range, rendered }`).
  - Added `crates/k1-cli/tests/lsp_step3.rs` testing goals inside match arms, between `let`/`have` statements, inside broken proofs, hover types + local/imported doc comments, and proving recording never changes check outcomes.
  - Verified `heather check --timings --profile` on `lib/std/num/nat.hthr` (745 decls, 815,736 elab steps, 573,533 kernel steps; `record_info` stays off so 0 extra steps are executed).

## Next

- **Step 4:** Go to definition (`textDocument/definition` across files and into `lib/`), find references (`textDocument/references`), document outline (`textDocument/documentSymbol`), workspace symbol search (`workspace/symbol`).
- **Step 5:** Completion (`Type::`, `.`, expected type, auto-import), formatting (`heather fmt`), quick fixes (unused imports).
- **Step 6:** Tree-sitter grammar repair + `lib/` parse test + `scripts/check-tree-sitter` + `scripts/zed-dev-extension`.
- **Step 7:** VS Code LSP client + goal Webview panel + doc/issue updates.

## Learned

- In `crates/elab-v2-arena/src/lib.rs`, `el.tried(|el| el.check_body(...))` previously rolled back `el.notes` on every failing declaration body; narrowing its undo predicate to `e.message == NOT_A_PART` (the only error it retries on) preserves all recorded goals and scopes inside broken proofs while still rolling back `NOT_A_PART` retries cleanly.
- Implementing `Drop` on `Elab` would extend NLL borrows past where `self.db.get_mut()` is used after elaboration; an explicit `el.run_and_harvest(|el| ...)` harvests cleanly on both `Ok` and `Err` without `Drop`.
