# Editor support — work log

Branch: `editor-support` (worktree `/home/minus/Kairos/Code/heather-editor`, merged `origin/master`).

## Done

- **Step 0 (`9282f29e8`):** Finalized design in `docs/infrastructure/editor-design.md`.
- **Step 1 (`64d1caa87`):** `heather lsp` supervisor/worker, unsaved overlays, declaration-by-declaration error recovery, `format_on_demand`, `heather check` vs `heather lsp` agreement tests, Zed extension shim updated.
- **Step 2 (`538c49d17`):** Cooperative cancellation (`heather_k1::cancel`), incremental `EditorSession` (`PinnedUpstream`, `DemandProbe`, `Module::copy` checkpoints, polymorphic statement-hash proof-only short-circuit), randomized edit-vs-fresh fuzz test, latency table in design doc.
- **Step 3 (`6ad05e253`):** On-demand per-declaration info tree (`crates/elab-v2-arena/src/info.rs`), `textDocument/hover` with types + local/imported `//` doc comments + proof goals, `heather/goal`, zero-overhead verification.
- **Step 4 (`17f77e7ed`):** Go to definition (local, same-file, cross-file, dot fields/methods, `import` paths, into `lib/`), find references (local & cross-file, token-level ignoring comments/strings), document outline (`documentSymbol`), workspace symbol search (`workspace/symbol`).
- **Step 5 (Completion, imports, formatting, quick fixes):**
  - Added `crates/k1-lsp/src/complete.rs` (`textDocument/completion` with trigger characters `.` and `:`) covering `import <prefix>`, `Type::<prefix>`, `expr.<prefix>` (info tree + syntactic half-typed fallback), expected-type constructors/members, locals, in-scope names, and auto-import (`additionalTextEdits` inserting `import <mod>;\n` for unimported project and `lib/std` modules).
  - Added `crates/k1-lsp/src/actions.rs`: `textDocument/formatting` via `heather_syntax_v2::format_source` (exact `heather fmt` output) and `textDocument/codeAction` (`quickfix`) to remove one or all unused imports.
  - Added conservative `detect_unused_imports` in `crates/k1-modules/src/editor.rs` (skipping `export import`, files with errors, and modules contributing active operators/instances/tactics/loop machinery) emitting warning diagnostics (`severity: 2`, `code: "unused-import"`, `tags: [1]`).
  - Added `Resolver::library_dir` so completion can discover `lib/std` modules.
  - Added `crates/k1-cli/tests/lsp_step5.rs` and unit tests in `actions.rs` and `complete.rs`.

## Next

- **Step 6:** Tree-sitter grammar repair + `lib/` parse test + `scripts/check-tree-sitter` + `scripts/zed-dev-extension`.
- **Step 7:** VS Code LSP client + goal Webview panel + doc/issue updates.

## Learned

- Ranking workspace symbols by `(match_rank, short_name_lowercase, qualified, path, start)` gives deterministic, intuitive ordering across namespaced and top-level names.
