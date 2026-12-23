# Editor support — work log

Branch: `editor-support` (worktree `/home/minus/Kairos/Code/heather-editor`, branched from `origin/claude/editor` at `431efaa7c`, parent `origin/master` `39bdada87`).

## Done

- **Step 0 (`9282f29e8`):** Finalized design in `docs/infrastructure/editor-design.md` after verifying all claims against K1 crates and Zed's current documentation.
- **Step 1 (Diagnostics from unsaved text, error recovery, `heather lsp`):**
  - Added `format_on_demand` flag on `Module` (`crates/elab-v2-arena/src/{lib.rs,omega.rs,tactics.rs}`, 3 surgical spots) so final on-demand errors format `mismatch` and `explain` identically to `heather check` without loading all imports or touching valid-path cost.
  - Added overlay-aware import discovery (`discover_for_editor`) sharing `resolve_import` in `crates/k1-modules/src/files.rs`, exposed `visibility_of` and `Index::within_ast`, and added declaration-by-declaration checker `crates/k1-modules/src/editor.rs` (restates broken theorems via `state()`, suppresses false cascades from broken defs/types with `Hint`, continues past syntax errors by clearing `decl_ast.errors` after reporting them).
  - Created `crates/k1-lsp` (`protocol.rs`, `worker.rs`, `supervisor.rs`) with `serde_json = "=1.0.108"` and wired `heather lsp` into `crates/k1-cli` (`src/lsp.rs`, `lib.rs`, `help.rs`). Supervisor runs `heather lsp --worker --supervised` under `ulimit -c 0; ulimit -v` (default 8 GiB) with per-declaration timeout and crash-skip recovery.
  - Updated `editors/zed/extension.toml` and `editors/zed/src/lib.rs` to launch `heather lsp`.
  - Added protocol unit tests and `crates/k1-cli/tests/lsp_step1.rs` testing `heather check` vs `heather lsp` agreement (exact line, col, and message on good and broken files), unsaved typing + unsaved imported overlays, theorem restatement + cascade hints, and syntax error recovery.

## Next

- **Step 2:** Incremental speed (`Module::copy` checkpoints, pinned `lazy::Index`, proof-only edit short-circuit), cooperative cancellation (`heather_k1::cancel` in `Levels::charge`, `Fuel::charge`, tactic loops, and `sat`), randomized edit-vs-fresh fuzz test (printing seed on mismatch), and latency measurements table in `docs/infrastructure/editor-design.md`.
- **Step 3:** Goals and types at cursor (on-demand single-declaration info tree, hover with type + doc comment + goal, `heather/goal`, `--timings` zero-overhead check).
- **Step 4:** Go to definition, find references, document outline, workspace symbols.
- **Step 5:** Completion (`Type::`, `.`, expected type, auto-import), formatting, quick fixes (unused imports).
- **Step 6:** Tree-sitter grammar repair + `lib/` parse test + `scripts/check-tree-sitter` + `scripts/zed-dev-extension`.
- **Step 7:** VS Code LSP client + goal Webview panel + doc/issue updates.

## Learned

- `Module::extend_in_place` refuses an `Ast` if `ast.errors` is non-empty (`crates/elab-v2-arena/src/lib.rs:444`); after collecting syntax errors for LSP diagnostics, clearing `decl_ast.errors` lets all surviving declarations elaborate cleanly.
- Rust 2024 reserves `gen` as a keyword.
- `Span` in `syntax-v2` does not implement `Ord`; use `(span.start, span.end)` as `BTreeMap` keys.
- `scripts/test` works smoothly with `nice -n 15 env CARGO_BUILD_JOBS=4 HEATHER_TEST_JOBS=1`; disk space at Step 1 build was 82 GiB free.
