# Editor support — work log

Branch: `editor-support` (worktree `/home/minus/Kairos/Code/heather-editor`, merged `origin/master` at `4f56c441b`).

## Done

- **Step 0 (`9282f29e8`):** Finalized design in `docs/infrastructure/editor-design.md`.
- **Step 1 (`64d1caa87`):** `heather lsp` (supervisor + `ulimit -v` worker), unsaved overlays, declaration-by-declaration error recovery (`state()` for broken theorems, cascade hints for broken defs/types), `format_on_demand`, exact `heather check` vs `heather lsp` agreement tests, Zed extension shim updated.
- **Step 2 (Incremental speed & cooperative cancellation):**
  - Added `heather_k1::cancel` (`crates/k1/src/cancel.rs`, zero `unsafe`, zero cost when inactive) and wired `(fuel & 0x3FF) == 0 && cancel::stopped()` into `Fuel::charge` (`k1` + `k1-arena`), `Levels::charge` (`elab-v2-arena`), and `sat::solve_until` / `Circuit::decide_until` (4096-conflict chunks for `bv_decide`).
  - Added `EditorSession` in `crates/k1-modules/src/editor.rs`: pinned upstream metadata (`PinnedUpstream`), `DemandProbe` avoiding upstream re-parsing on edits that don't demand new imports, single-parse `discover_for_editor_ast`, periodic `Module::copy` checkpoints (+ checkpoint 0 + post-slow checkpoints), `state()` fast-forwarding of untouched theorems, and proof-only short-circuiting using exported statement hashes `(univ_params, ty)` (works for polymorphic `<α>` theorems too when universes stay identical).
  - Wired `superseded: Arc<AtomicBool>` in `crates/k1-lsp/src/worker.rs` so `didChange`/`didClose`/`shutdown`/`exit` immediately cancel an in-flight check; fractional `--timeout-secs` enforces per-declaration deadlines cleanly.
  - Added randomized edit-vs-fresh fuzz test (`crates/k1-modules/tests/editor_incremental.rs`, 144 edits across 6 real `lib/std` files including 1,625-line `nat.hthr`, prints seed on mismatch) + protocol cancellation/timeout tests (`crates/k1-cli/tests/lsp_step2.rs`).
  - Measured end-to-end LSP latencies on small, large `lib/std`, and slow-proof files at top/middle/end and recorded the table in `docs/infrastructure/editor-design.md`.

## Next

- **Step 3:** Goals and types at cursor (on-demand per-declaration info tree in `elab-v2-arena`, `textDocument/hover` with type + doc comment + goal/context, `heather/goal` custom RPC, `--timings` step-count verification showing 0% overhead when off).
- **Step 4:** Go to definition, find references, document outline, workspace symbols.
- **Step 5:** Completion (`Type::`, `.`, expected type, auto-import), formatting (`heather fmt`), quick fixes (unused imports).
- **Step 6:** Tree-sitter grammar repair + `lib/` parse test + `scripts/check-tree-sitter` + `scripts/zed-dev-extension`.
- **Step 7:** VS Code LSP client + goal Webview panel + doc/issue updates.

## Learned

- Eliminating redundant parses of the open file (3× -> 1×) and avoiding re-parsing upstream files via `DemandProbe` dropped `lib/std/num/nat.hthr` proof-edit latency to ~8–9 ms across top/middle/end (vs ~110 ms fresh).
- K1's `fast.rs` intercepts structural `Nat` `add`/`mul`, so synthetic slow-computation tests use `countdown`/`burn` on `Nat` or an inductive type.
- Polymorphic `<A>` theorems whose proof specializes `A` to `Type` change universe arity (`0 -> 1`) if their proof is replaced by `{ ?goal }` and restated via `state()`; hashing the exported statement `(univ_params, ty)` detects this automatically and preserves exact edit-vs-fresh equivalence.
- Disk space at Step 2 release build: 80 GiB free.
