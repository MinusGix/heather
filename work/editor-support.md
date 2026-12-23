# Editor support — work log

Branch: `editor-support` (worktree `/home/minus/Kairos/Code/heather-editor`, branched from `origin/claude/editor` at `431efaa7c`, parent `origin/master` `39bdada87`).

## Done

- **Step 0 (Design document):** Verified all claims in `docs/infrastructure/editor-design.md` against K1 crates (`k1-cli`, `k1-modules`, `elab-v2-arena`, `k1`, `k1-arena`, `sat`, `syntax-v2`), inspected `legacy-final-2026-12:crates/lsp` and `crates/elab/src/info.rs`, checked Zed's current extension/LSP docs, and wrote the full design in `docs/infrastructure/editor-design.md`.

## Next

- **Step 1:** Errors — create `crates/k1-lsp`, wire `heather lsp` (with supervisor + `ulimit -v` worker), add overlay-aware discovery and declaration-by-declaration checking with error recovery (`state()` for failed theorems, cascade suppression hints for failed defs/types), fix `on_demand()` error formatting so LSP matches `heather check` verbatim, add protocol tests and a `heather check` vs LSP agreement test, and update Zed extension shim to invoke `heather lsp`.
- **Step 2:** Incremental speed (`Module::copy` checkpoints, proof-only short-circuit), cooperative cancellation (`heather_k1::cancel`), randomized edit-vs-fresh fuzz test, latency table in design doc.
- **Step 3:** Goals and types at cursor (on-demand per-declaration info tree, hover, `heather/goal`, doc comments, `--timings` zero-overhead verification).
- **Step 4:** Go to definition, find references, document outline, workspace symbols.
- **Step 5:** Completion (including `Type::`, `.`, expected type, auto-import), formatting (`heather fmt`), quick fixes (unused imports).
- **Step 6:** Tree-sitter grammar repair + `lib/` parse test + `scripts/check-tree-sitter` + `scripts/zed-dev-extension`.
- **Step 7:** VS Code LSP client + goal Webview panel + doc/issue updates.

## Learned

- `Module::copy` is implemented in `crates/elab-v2-arena/src/omega.rs:66`.
- `on_demand()` has exactly two call sites: `crates/elab-v2-arena/src/tactics.rs:200` (`mismatch`) and `crates/elab-v2-arena/src/lib.rs:619` (`explain`).
- Both `k1` and `k1-arena` meter through `heather_k1::expr::Fuel::charge`, and `elab-v2-arena` meters through `Levels::charge` (via `Arena::tick`). `Elab::undoing` already propagates `e.is_resource_error()` immediately without backtracking.
- `serde_json` (`1.0.108`) is already present in `~/.cargo/registry/cache`.
- Workspace enforces `#![forbid(unsafe_code)]`, so `ulimit -v` in a supervisor-spawned `sh -c` wrapper is the clean, safe way to cap worker memory without unsafe FFI.
- Zed extensions (`wasm32-wasip2`) cannot register custom UI panels/WebViews today; goals in Zed are displayed via `textDocument/hover` and `?hole` diagnostics (including optional inline diagnostics), while `heather/goal` serves VS Code's Webview panel.
- Disk space check at start: 82 GiB free on `/dev/sdc2`.
