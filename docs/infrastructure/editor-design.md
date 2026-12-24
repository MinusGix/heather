# Editor support: design

Status: decided in Step 0 (`editor-support`, based on `39bdada87`, 2026-12-23).
Every claim about existing code was checked against the K1 workspace before
writing this document.

## 1. Command and crate layout

The server is a subcommand of the existing `heather` binary:

```sh
heather lsp [--memory-gib N] [--timeout-secs N]
heather lsp --worker
```

One binary (`heather`) is all a user installs. Both Zed (`editors/zed`) and VS
Code (`editors/vscode`) launch `heather lsp`. Project and library discovery
reuse `crates/k1-cli/src/{project.rs,library.rs}` and `heather_k1_modules::files::Roots`
directly, so the server resolves projects, standalone files, checkout `lib/`,
and `HEATHER_LIB_DIR` identically to `heather check`.

The LSP implementation lives in a new workspace crate `crates/k1-lsp`
(`heather-k1-lsp`), called from `crates/k1-cli`. That keeps `serde_json` and
protocol code out of the compiler crates and keeps `k1-cli`'s subcommand table
small.

### New dependencies

| Crate | Version | Reason |
|---|---|---|
| `serde_json` | `1.0` (`=1.0.108`) | JSON-RPC / LSP wire messages. The workspace has no JSON library; `serde_json` is the standard Rust choice and is what the legacy `crates/lsp` used. |

No other new dependencies are needed. Content-Length stdio framing, UTF-16
position conversion, URI percent-decoding, and deterministic `BTreeMap` indices
are small and self-contained (matching legacy `crates/lsp`). No hash maps with
random seeds are used anywhere output order can show.

## 2. Checking open buffers and recovering from errors

Verified building blocks:
- `heather_k1_modules::files::Roots` and `discover_all` resolve imports,
  `self::`/`super::`, and library roots (`crates/k1-modules/src/files.rs`).
- `check_files` checks imports with the on-disk segment/receipt cache
  (`crates/k1-modules/src/lib.rs:1172`), stopping at the first error and
  refusing all modules when any file has a parse error.
- `lazy::Index`, `Module::copy` (`crates/elab-v2-arena/src/omega.rs:66`), and
  `state()` (`crates/k1-modules/src/lib.rs:460`) already support checking a file
  one declaration at a time and snapshotting between declarations.

### Unsaved overlays and multi-error checking

1. **Discovery with overlays.** Add an overlay-aware discovery path in
   `k1-modules::files` so unsaved buffers in memory override on-disk files for
   both the open file and any other open file it imports.
2. **Imports first.** Check imported modules with `check_files` using the
   project's `target/cache` (or a per-server scratch cache when a file is not in
   a project). If an import itself has an error, report it on the import (or on
   that open buffer) without crashing the session.
3. **Open file, declaration by declaration.** Parse with `syntax_v2::parse_file`
   (which recovers at the next declaration keyword and keeps surviving roots).
   Report all syntax errors, then elaborate each surviving root in source order:
   - On failure of a `theorem`, record the error, rewind the failed declaration
     (which `Module` already does automatically), and **state** the theorem as
     an axiom (via `state()`) so later declarations that cite it still check
     without cascading false errors.
   - On failure of a `fn` or nominal declaration (`inductive`, `struct`,
     `coinductive`, `mutual`), record its error and record its declared names in
     a `failed_decls` set. If a later declaration fails while mentioning one of
     those names, report a brief hint naming the broken declaration instead of a
     misleading cascade error (unless it fails for an unrelated reason before
     touching the broken name).
   - Keep going through the rest of the file so one broken declaration never
     hides errors in later ones.
4. **Matching `heather check` error texts without loading all imports.**
   Verified in the code: `self.on_demand()` has exactly two call sites:
   - `crates/elab-v2-arena/src/tactics.rs:200` (`mismatch`, suppresses
     expected/found formatting),
   - `crates/elab-v2-arena/src/lib.rs:619` (`explain`, skips re-elaborating a
     kernel-rejected declaration).
   Those checks exist so a speculative failure caused by an unloaded import
   doesn't waste time formatting before `attempt()` supplies the missing slot
   and retries. When an error is *final* (no pending `wanted` imports remain),
   we enable full error formatting / explanation (or retry that one declaration
   with formatting enabled). Thus on-demand checking produces the exact same
   error span and text as `heather check` without loading all imports.

## 3. Incremental speed after an edit

1. **Pinned import prefix.** Keep the built `Index` / import state while the
   file's imports (and imported buffers' texts) have not changed.
2. **Declaration checkpoints.** Keep periodic `Module::copy` snapshots (and
   loaded slot bitsets) between declarations, plus a hash of each root's tokens
   and its header/signature tokens.
3. **Prefix reuse.** On edit, find the first root whose tokens changed. Start
   from the nearest checkpoint before it, skipping untouched prefix roots.
   - Note two traps verified in `crates/k1-modules/src/lazy.rs`:
     1. `Loaded::supply` can trigger a restart (`self.restart = Some(new)`) when
        an early import (default-arg source, `#` helper, or `grind` rule) is
        demanded late. Snapshots taken before a restart are discarded.
     2. `within` derives initial operator designations, tactics, helpers,
        `live`, and `grind` flags from the whole file's tokens. If an edit
        changes those file-wide requirements, discard snapshots and restart from
        the import prefix.
4. **Proof-only edit short-circuit.** If an edit changes *only* the body of a
   `theorem` whose signature does not infer universes (and the module does not
   use `grind` or custom tactics, the same condition as `together.rs`), no
   declaration after it can depend on the proof: stop checking immediately after
   that theorem and reuse the cached diagnostics for later declarations.
   If a definition, statement, instance, or `register` changes, re-check the
   affected suffix.

## 4. Stopping an out-of-date check (cancellation)

Each edit bumps a shared `AtomicU64` generation counter (and sets the current
check's `AtomicBool` stop flag). Incoming LSP messages are read on a dedicated
reader thread so edits arrive immediately while the worker thread is checking,
coalescing bursts of keystrokes before starting the next check.

Cooperative cancellation hooks live in a tiny `heather_k1::cancel` module (next
to `heather_k1::nesting`, zero `unsafe`):
- A global `ACTIVE: AtomicUsize` tracks how many threads currently have a cancel
  flag installed. When `ACTIVE == 0` (always in `heather check` and tests),
  `cancel::stopped()` returns `false` with a single relaxed atomic load.
- Checked once every 1024 charges (`(fuel & 0x3FF) == 0`) in:
  - `Levels::charge` (`crates/elab-v2-arena/src/levels.rs:196`, reached by
    `Arena::tick` and every level operation),
  - `Fuel::charge` (`crates/k1/src/expr.rs:276`, shared by both the reference
    kernel `k1` and the fast arena kernel `k1-arena`),
  - Tactic search loops (`grind`, `ground`, `omega`, `linarith`, `ring`, `simp`),
  - `crates/sat`: slice CaDiCaL's conflict budget (e.g. 4096 conflicts per
    chunk) or wire a tiny `CaDiCaL::Terminator` in `src/shim.cpp` that polls the
    thread's cancel flag.
- Cancellation returns a resource error (`is_resource_error() == true`), which
  `Elab::undoing` (`crates/elab-v2-arena/src/lib.rs:1278`) already propagates
  immediately without backtracking.

## 5. Memory and time limits

The workspace enforces `#![forbid(unsafe_code)]`, and a runaway proof must never
OOM the user's machine or kill the editor session.

`heather lsp` runs as a **supervisor + worker** pair:
- **Supervisor** (`heather lsp`): speaks LSP stdio with the editor, mirrors all
  open document texts, and spawns `heather lsp --worker` over pipes.
- **Memory limit**: on Unix, the supervisor starts the worker via
  `sh -c 'ulimit -c 0; ulimit -v <KiB>; exec "$0" "$@"'` (default 8 GiB,
  configurable via `--memory-gib` / `HEATHER_LSP_MEMORY_GIB`). On Linux this
  enforces hard virtual address space limits identical to `scripts/capped`.
  (Note: macOS ignores `ulimit -v` / `RLIMIT_AS`; on macOS the per-declaration
  timeout still applies.)
- **Time limit**: we deliberately do **not** use `ulimit -t` on the worker,
  because a long-lived LSP worker runs across hours of editing and cumulative
  CPU time would kill healthy sessions. Instead, each declaration check has a
  per-declaration wall-clock timeout (default 30 s, configurable via
  `--timeout-secs` / `HEATHER_LSP_TIMEOUT_SECS`) that sets the cancel flag; if
  the worker does not respond within +5 s after that deadline, the supervisor
  kills it.
- **Crash recovery**: before elaborating each declaration, the worker sends an
  internal notification (`heather/internal/checking` with `{ uri, declHash,
  name, span }`) on its pipe. If the worker dies (OOM, signal, panic, or kill),
  the supervisor records `(uri, declHash)` in a skip list, restarts a fresh
  worker, replays all open documents (passing the skip list), and publishes an
  error diagnostic on that declaration ("checking this declaration hit the
  memory or time limit; edit it to try again"). Editing the declaration changes
  its hash and automatically retries it.

## 6. Goals and types at the cursor

Recording follows the design of `docs/elaborator/info-tree-design.md`, adapted
for K1's declaration-local arena:
- **Zero cost when off.** Recording is stored as an `Option<InfoRecorder>` on
  `Elab`, off by default. Batch checks (`heather check`) and normal diagnostic
  checks never turn it on, so `heather check --timings` step counts are
  unchanged.
- **On-demand single-declaration recording.** When the editor asks for
  `textDocument/hover` or `heather/goal` at a position, the server finds the
  enclosing declaration, checks a small cache keyed by `(uri, decl_hash)`, and
  on a miss re-elaborates *only that one declaration* from its preceding
  `Module` checkpoint with recording enabled.
- **Three record sites in `elab-v2-arena`:**
  1. `check_at` (`crates/elab-v2-arena/src/lib.rs:1074`): records `Expected`
     `(span, ctx_snapshot, lets_snapshot, expected_local)`.
  2. `infer_open` (`crates/elab-v2-arena/src/lib.rs:1810`): records `Inferred`
     `(span, inferred_local)`.
  3. `block.rs` (`statements`, `after_fact`): records `Scope`
     `(stmt_end..block_end, ctx_snapshot, lets_snapshot)` so positions between
     statements see preceding `let`/`have`/assignments.
  - `undoing` (`crates/elab-v2-arena/src/lib.rs:1264`) truncates the recorder's
    vec alongside `ctx`/`lets`, so discarded attempts never leak into the tree.
- **Harvest before reset.** Because the solver arena resets per declaration,
  `Elab` spells recorded items at the end of the declaration (whether it
  succeeded or failed) using `tactics.rs`'s `format_local` and `format_context`,
  producing plain `InfoItem`s (`kind`, `span`, `ty`, `context`). Spelling on
  failure guarantees goals still appear on broken proofs.
- **Doc comments.** Leading `//` comment lines directly above a declaration are
  extracted from source gaps at hover time and shown alongside the type.

## 7. What Zed can show today (verified against Zed docs)

Checked against Zed's current documentation:
- Developing extensions (WASM `wasm32-wasip2`, capabilities, Install Dev
  Extension): <https://zed.dev/docs/extensions/developing-extensions>
- Language extensions (Tree-sitter + `[language_servers.<id>]` in
  `extension.toml`): <https://zed.dev/docs/extensions/languages>
- Configuring languages & LSP settings:
  <https://zed.dev/docs/configuring-languages>
- Diagnostics (underlines, scrollbar, Project Diagnostics multi-buffer, inline
  Error Lens diagnostics): <https://zed.dev/docs/diagnostics>
- Inlay hints (`textDocument/inlayHint`):
  <https://zed.dev/docs/inlay-hints>
- Outline panel (Tree-sitter + LSP symbols):
  <https://zed.dev/docs/outline-panel>

**Key finding on custom goal views in Zed:** Zed extensions compile to
WebAssembly (`wasm32-wasip2`) and can contribute languages, Tree-sitter
grammars, language servers, themes, debuggers, snippets, and MCP servers. They
**cannot** register custom UI sidebars or WebView panels today (unlike VS
Code).

Therefore, goals are surfaced through the channels Zed natively supports, while
also exposing the structured RPC for VS Code (and any future Zed panel API):
1. **`textDocument/hover`** (primary in Zed): hovering or invoking `editor:
   hover` anywhere in a proof shows the expression's type (and doc comment on a
   name) plus the goal and hypotheses in scope (`x : Nat\n⊢ P`), rendered as
   Markdown.
2. **`textDocument/publishDiagnostics`**: unsolved `?hole`s report their goal
   and context as diagnostics, visible in hover, Project Diagnostics, and
   Zed's optional inline diagnostics (`"diagnostics": { "inline": { "enabled":
   true } }`).
3. **`heather/goal`** custom request (`{ goal, context, range, rendered }`):
   consumed by VS Code's side-by-side Webview goal panel (Step 7) and available
   to any future Zed panel API.

## 8. Feature comparison with the legacy server (`legacy-final-2026-12:crates/lsp`)

| Legacy server feature | Status in K1 server | Notes |
|---|---|---|
| Diagnostics on open, change, save with unsaved overlays of other open files | **Brought back** | Declaration-by-declaration with error recovery and `state()` for broken theorems; matches `heather check` verbatim. |
| Stopping a running check when text changes | **Brought back** | Cooperative `heather_k1::cancel` checked every 1024 fuel charges in elaborator, both kernels, tactics, and SAT; plus supervisor watchdog. |
| Prefix reuse across edits | **Done differently** | Pinned import `lazy::Index` + per-declaration `Module::copy` checkpoints + proof-only edit short-circuit (legacy only cached the import prefix and re-checked the whole file). |
| Hover with type and goal | **Brought back** | On-demand single-declaration info tree (zero cost during normal checks), plus leading `//` doc comments on names. |
| `heather/goal` (`{ goal, context, range, rendered }`) | **Brought back** | Same JSON shape for VS Code's goal view and future clients. |
| Hover on `import` explaining why it is needed | **Done differently** | K1 does not track per-import explanation reasons (`ImportExplanation` was removed with the old elaborator). Instead, hovering an `import` path shows the resolved file path and lets go-to-definition jump to it; unused-import detection checks whether any loaded import slot belongs to that module. |
| Document outline (`textDocument/documentSymbol`) | **Brought back** | Built from `syntax-v2` AST, including namespaces, mutual blocks, constructors, and fields. |
| Workspace symbol search (`workspace/symbol`) | **Brought back** | Deterministic `BTreeMap` index across open buffers, project `src/`, and library files. |
| Completion after `Type::`, after `.`, and from expected type (including unparseable buffers) | **Brought back & extended** | Same three contexts plus in-scope names and auto-import `additionalTextEdits` for library/project symbols not yet imported. |
| Quick fixes for unused imports (one or all) | **Brought back** | `textDocument/codeAction` (`quickfix`) removing one or all unused imports. |
| Go to definition (`textDocument/definition`) | **New** | Resolves local binders, declarations, constructors, fields, cross-file imports, and `lib/` modules. |
| Find references (`textDocument/references`) | **New** | Searches open buffers and project files with scope-aware resolution. |
| Formatting (`textDocument/formatting`) | **New** | Calls `heather_syntax_v2::format_source`, matching `heather fmt` byte for byte. |
| Self-limiting memory & crash recovery | **New** | Supervisor + `ulimit -v` worker with per-declaration timeout and crash isolation. |
| Demand-first `DeclRecordCache` / cyclic SCC replay (`demand.rs`) | **Left out** | K1 modules are acyclic and already use `k1-modules` segments, receipts, and `lazy::Index` on-demand slot hydration; `DeclRecordCache` no longer exists. |

## 9. Latency measurements (Step 2)

Measured end-to-end over LSP stdio (`target/release/heather lsp`, self-capped
worker, warm segment cache) as the median of 3 `textDocument/didChange` →
`textDocument/publishDiagnostics` round trips vs. fresh `didOpen` of the edited
text. Machine: 16 CPUs, load average `7.02 5.76 4.50` (busy host running other
work, benchmark run under `nice -n 15`).

| File | Edit position | Edit kind | Fresh open (ms) | Incremental edit (ms) |
|---|---|---|---|---|
| `examples/first-steps/add.hthr` (27 lines) | top | proof edit (`{ ?goal }`) | 0.6 | 0.4 |
| `examples/first-steps/add.hthr` (27 lines) | middle | proof edit (`{ ?goal }`) | 0.3 | 0.3 |
| `examples/first-steps/add.hthr` (27 lines) | end | proof edit (`{ ?goal }`) | 0.3 | 0.3 |
| `lib/std/num/nat.hthr` (1,625 lines, 95 theorems) | top | proof edit (`{ ?goal }`) | 106.9 | 8.4 |
| `lib/std/num/nat.hthr` (1,625 lines, 95 theorems) | middle | proof edit (`{ ?goal }`) | 110.2 | 8.7 |
| `lib/std/num/nat.hthr` (1,625 lines, 95 theorems) | end | proof edit (`{ ?goal }`) | 109.0 | 9.4 |
| `lib/std/data/list/list.hthr` (1,679 lines, 209 theorems) | top | universe-changing edit (`<A>`) | 175.8 | 147.6 |
| `lib/std/data/list/list.hthr` (1,679 lines, 209 theorems) | middle | universe-changing edit (`<A>`) | 184.8 | 88.2 |
| `lib/std/data/list/list.hthr` (1,679 lines, 209 theorems) | end | universe-changing edit (`<A>`) | 178.3 | 22.3 |
| Slow-proof file (~600 ms `Refl()` in middle, 25 theorems) | top | proof edit before slow proof | 632.3 | 0.4 |
| Slow-proof file (~600 ms `Refl()` in middle, 25 theorems) | middle | edit slow proof itself | 0.7 | 0.5 |
| Slow-proof file (~600 ms `Refl()` in middle, 25 theorems) | end | proof edit after slow proof | 614.6 | 0.3 |

Notes:
- On `lib/std/num/nat.hthr`, proof edits anywhere in the 1,625-line file
  short-circuit after elaborating the single edited theorem (~8–9 ms, 12–13×
  faster than fresh open).
- On `lib/std/data/list/list.hthr`, replacing a proof of a `<A>` theorem whose
  original proof specialized `A : Type` with `{ ?goal }` changes its restated
  universe arity (`0` → `1`), so the incremental checker detects the statement
  hash change and re-checks the suffix from the nearest checkpoint before the
  edit (8× faster at the end, 2× faster in the middle, matching fresh open
  exactly).
- On the slow-proof file, edits before the slow proof short-circuit in 0.4 ms
  and edits after it resume from a post-slow checkpoint in 0.3 ms.

## 10. Open questions for Minus

- **Q50 (Goal display in Zed beyond hover):** Since Zed extensions cannot add
  a custom side panel today, hover + `?hole` diagnostics are the native way to
  read goals in Zed. Would you also want either (a) optional inlay hints showing
  the remaining goal at the end of proof lines when inlay hints are enabled, or
  (b) an opt-in server setting that mirrors the goal at the last hovered/edited
  position to a temporary `.heather-goal.md` file so you can open it in Zed's
  built-in Markdown preview pane (the `zed-lean4` pattern)? For now we proceed
  with hover + `?hole` diagnostics + `heather/goal` (for VS Code).
- **Q51 (Default limits in `heather lsp`):** We default the worker to 8 GiB
  virtual address space (`--memory-gib 8`, matching `scripts/capped`) and 30 s
  per declaration (`--timeout-secs 30`). Let us know if you prefer tighter or
  looser defaults for large library proofs (for example, `lib/std` files with
  heavy `bv_decide` or `omega` proofs).
- **Q52 (Auto-import style on completion):** When completing a symbol from an
  unimported module (e.g., `List` from `std::data::list`), we insert a plain
  `import std::data::list;` at the end of the file's import block (matching the
  dominant style in `lib/`), rather than selective `import std::data::list::{List};`.
  Let us know if you prefer selective imports.
