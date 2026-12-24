# Editor support — work log

Branch: `editor-support` (worktree `/home/minus/Kairos/Code/heather-editor`, merged `origin/master`).

## Done

- **Step 0 (`9282f29e8`):** Finalized design in `docs/infrastructure/editor-design.md`.
- **Step 1 (`64d1caa87`):** `heather lsp` supervisor/worker, unsaved overlays, declaration-by-declaration error recovery, `format_on_demand`, `heather check` vs `heather lsp` agreement tests, Zed extension shim updated.
- **Step 2 (`538c49d17`):** Cooperative cancellation (`heather_k1::cancel`), incremental `EditorSession` (`PinnedUpstream`, `DemandProbe`, `Module::copy` checkpoints, polymorphic statement-hash proof-only short-circuit), randomized edit-vs-fresh fuzz test, latency table in design doc.
- **Step 3 (`6ad05e253`):** On-demand per-declaration info tree (`crates/elab-v2-arena/src/info.rs`), `textDocument/hover` with types + local/imported `//` doc comments + proof goals, `heather/goal`, zero-overhead verification.
- **Step 4 (Definitions, uses, outline, search):**
  - Added `crates/k1-lsp/src/nav.rs` and wired `textDocument/definition`, `textDocument/references`, `textDocument/documentSymbol`, and `workspace/symbol` in `worker.rs`.
  - Go to definition resolves local binders (params, `let`/`have`/`const`/`var`, lambdas, `match` pattern/IH vars, `if` captures, `for` vars), dot receiver fields/methods (using info-tree receiver type), module-qualified and namespace/type-qualified names, same-file declarations, cross-file project imports, `import` statements (including selective `import m::{name};`), and library symbols inside `lib/`.
  - Find references scans tokens (ignoring comments/strings) for both local binders and cross-file project declarations, respecting `includeDeclaration`.
  - Document outline (`documentSymbol`) nests namespaces, inductives/constructors, structs/classes/fields, functions/methods/theorems/axioms; workspace search (`workspace/symbol`) indexes open buffers and project `.hthr` files deterministically.
  - Added `crates/k1-cli/tests/lsp_step4.rs` and `nav::tests`.

## Next

- **Step 5:** Completion (`Type::`, `.`, expected type, in-scope names, auto-import `additionalTextEdits` for unimported project/library modules, including unparseable buffers), formatting (`textDocument/formatting` matching `heather fmt` byte-for-byte), quick fixes (`textDocument/codeAction` removing one or all unused imports, plus unused-import warning diagnostics).
- **Step 6:** Tree-sitter grammar repair + `lib/` parse test + `scripts/check-tree-sitter` + `scripts/zed-dev-extension`.
- **Step 7:** VS Code LSP client + goal Webview panel + doc/issue updates.

## Learned

- Ranking workspace symbols by `(match_rank, short_name_lowercase, qualified, path, start)` gives deterministic, intuitive ordering across namespaced and top-level names.
