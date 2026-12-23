# Area 8: Editors and Web

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`)
- **Ledger coverage:** 56 / 56 files (`11,785` lines, 0 unread; plus 6 crate integration test files read in full)
- **Opponent pass:** 12 findings challenged; **0 removed**, **7 reclassified** (tightened `B`/`E`/`F` → `A`/`C` because `origin/claude/editor` has zero code — only 83 lines of undecided notes — and `issues/k1-legacy-examples-and-web.md` is an open proposal), **all 12 underlying gaps confirmed**.

---

## Findings

### E-01 — Language server (`heather-lsp`) core protocol, overlays, symbols, and interruption removed
- **Class:** A (legacy crate deleted in `docs/kernel/k1-cutover-plan.md:68` with no settled rebuild or drop decision; `origin/claude/editor` commit `431efaa7c` contains zero code — only an 83-line note stating *"Nothing here is built, measured or decided"*, `docs/infrastructure/editor-design.md:3`)
- **Area:** 8 (Editors and web)
- **What you could do before:** `crates/lsp/src/main.rs` (1,478 lines; verified by 1,061-line `crates/lsp/tests/protocol.rs`) ran a JSON-RPC 2.0 server (`heather-lsp`) supporting `didOpen`/`didChange`/`didSave`/`didClose`, UTF-16 `publishDiagnostics` with error codes, message coalescing + mid-check cancellation (`superseded: Arc<AtomicBool>` into `Elaborator::set_interrupt`, `main.rs:144-205,521-523`), unsaved multi-file overlays (`collect_overlays`, `main.rs:841-868`) including cyclic SCCs, and `documentSymbol` / `workspace/symbol` (`main.rs:1174-1244`).
- **What happens today:** `crates/lsp/` is deleted; `crates/k1-cli/src/lib.rs:108-181` has no `lsp` command; K1 has no check-interruption hook (`solve.rs:754` and `k1/src/expr.rs:276` only count fuel).
  - Searches: (1) `grep -rnE "heather-lsp|DemandPrefix|MemberCatalog|hover_import|code_actions" crates/` → 0 hits; (2) `grep -rniE "\blsp\b|language_server|textDocument|jsonrpc|heather/goal" crates/` → 0 hits; (3) `grep -rnE "set_interrupt|publishDiagnostics|documentSymbol" crates/` → 0 hits.
- **Who used it:** Zed extension (`editors/zed/`), interactive proof authors, `crates/lsp/tests/protocol.rs` (10 end-to-end tests).
- **Why it matters:** Editors have zero live checking, diagnostics, or symbol navigation for Heather today.
- **How to get it back:** Rebuild `heather lsp` over `k1-modules` + cancellation flag in `Arena::tick`/`Fuel::charge` (size: large; sketched on `origin/claude/editor`).
- **How sure:** Certain.

### E-02 — Info tree, expression/goal hover (`textDocument/hover`), and infoview (`heather/goal`) missing
- **Class:** A (no settled decision; undecided design note only in `origin/claude/editor:docs/infrastructure/editor-design.md:3,39-48`)
- **Area:** 8 (Editors and web)
- **What you could do before:** `crates/lsp/src/main.rs:1066-1122` answered `textDocument/hover` (inferred/expected type + proof goal) and custom `heather/goal` (`{ goal, context, range, rendered }`); `crates/web/src/lib.rs:344-370` exposed `goal_at` / `type_at` to the browser infoview.
- **What happens today:** `elab-v2-arena` has no span-indexed info tree; `tactics.rs:182-195,406` only formats goals on errors or `?hole`.
  - Searches: (1) `grep -rnE "InfoItem|InfoKind|goal_at|type_at|set_info_tree" crates/` → 0 editor hits; (2) `grep -rnE "info_tree|cursor_goal|\bhover\b|GoalReport" crates/` → 0 hits; (3) `grep -rnE "report_goal|format_context" crates/` → error/hole reporting in `tactics.rs` only.
- **Who used it:** `crates/lsp`, `crates/web`, `crates/web/tests/info.rs`.
- **Why it matters:** Without cursor goal/type inspection, authors must edit source to insert `?goal` holes just to see types or proof states.
- **How to get it back:** Rebuild span-indexed info capture in `elab-v2-arena` (`check_at`/`infer_open`/`block.rs`) and expose via LSP (size: medium).
- **How sure:** Certain.

### E-03 — Context-aware completions (`Type::`, `expr.`, expected-type, half-typed fallback) missing
- **Class:** A (no settled decision; undecided item in `origin/claude/editor:docs/infrastructure/editor-design.md:63,69`)
- **Area:** 8 (Editors and web)
- **What you could do before:** `crates/lsp/src/completions.rs` (1,051 lines; tested in `protocol.rs:365-487`) maintained a `MemberCatalog` answering `textDocument/completion` on `.` and `:` for `Type::member`, `expr.field/method`, and expected-type constructors/members — with syntactic fallbacks when a half-typed file failed to parse.
- **What happens today:** Zero completion support in `crates/`.
  - Searches: (1) `grep -rnE "MemberCatalog|expected_type_head|enclosing_expected_type" crates/` → 0 hits; (2) `grep -rnE "textDocument/completion|completionProvider|CompletionItem" crates/` → 0 hits; (3) `grep -rnE "triggerCharacters|insertText|KIND_CONSTRUCTOR" crates/` → 0 hits.
- **Who used it:** `crates/lsp` users, `crates/lsp/tests/protocol.rs`.
- **Why it matters:** Discovering methods, record fields, and constructors in a 1,000-file library requires manual grep without editor completion.
- **How to get it back:** Rebuild on top of `k1-modules` symbol indexes + E-02 info tree (size: medium).
- **How sure:** Certain.

### E-04 — Import-reason hover and unused-import quick-fix code actions missing
- **Class:** A (no settled decision; undecided items in `origin/claude/editor:docs/infrastructure/editor-design.md:66,70`)
- **Area:** 8 (Editors and web)
- **What you could do before:** `crates/lsp/src/import_hover.rs` (284 lines) explained on hover why any `import` was required or unused; `crates/lsp/src/code_actions.rs` (344 lines) offered per-import and `"Remove all unused imports"` (`source.fixAll`) quick fixes (`protocol.rs:236-363`).
- **What happens today:** Neither `ImportExplanation` nor `LintFix` nor an LSP exists.
  - Searches: (1) `grep -rnE "ImportExplanation|ImportUseReason|LintFix|UnusedImport" crates/` → 0 hits; (2) `grep -rniE "unused_import|explain_import|quickfix" crates/` → 0 hits; (3) `grep -rniE "No semantic contribution|lint/unused-import" crates/` → 0 hits.
- **Who used it:** `crates/lsp` users, `crates/lsp/tests/protocol.rs`.
- **Why it matters:** One-click cleanup of dead imports and hover inspection of why an import exists are gone.
- **How to get it back:** Rebuild once M-03 (`ImportExplanation`/unused-import detection) and E-01 (`heather lsp`) exist (size: small on top of M-03 + E-01).
- **How sure:** Certain.

### E-05 — Demand-first read-only cache replay for editor edits only partially replaced by `Client::check`
- **Class:** C (partly there in `crates/k1-modules/src/lazy.rs:505-609`, weaker)
- **Area:** 8 (Editors and web)
- **What you could do before:** `crates/lsp/src/demand.rs` (1,329 lines) checked editor buffers read-only against warm disk caches (`DeclRecordCache`/`VerdictStorePool`) for both acyclic and cyclic closures, reusing in-memory `DemandPrefix` across edits without disk writes while preserving full diagnostics, info tree, lints, and completions (`protocol.rs:582-691`).
- **What happens today:** `crates/k1-modules/src/lazy.rs:505-609` (`Build::with_client`, `Client::check`) checks edits of one file against pinned lazy imports without writing segments, but:
  1. Refuses files with `export` imports (`lazy.rs:517`: `"expected non-exporting client"`).
  2. Refuses any import-list change (`lazy.rs:599-601`: `"imports changed"`).
  3. Stops at the first error (`k1-modules/src/lib.rs:763`).
  4. Supports only one buffer string — no unsaved overlays for other open upstream files.
  5. On any error, `Client::check` (`lazy.rs:603-607`) falls back to `compile_full`, reloading all imports (losing demand-first speed on every error because `tactics.rs:200` and `lib.rs:619` skip `mismatch`/`explain` when `on_demand()` is true).
  - Searches: (1) `grep -rnE "DemandPrefix|VerdictStorePool|DeclRecordCache" crates/` → 0 hits; (2) `grep -rnE "with_client|pub struct Client" crates/` → `lazy.rs:505,514,593`; (3) direct inspection of `lazy.rs:514-609`, `tactics.rs:200`, `lib.rs:619`.
- **Who used it:** `crates/lsp`, `crates/k1-modules/examples/hydration.rs`.
- **Why it matters:** `Client::check` is a strong start (~28 µs on `std`), but an editor needs multi-file overlays, import edits, exporting modules, and fast error formatting without falling back to `compile_full`.
- **How to get it back:** Extend `k1-modules/src/lazy.rs` to allow `export`, import reloads, overlays, and on-demand error printing (size: medium).
- **How sure:** Certain.

### E-06 — WebAssembly runtime (`crates/web`) and `heather web-bundle` removed
- **Class:** A (deleted in `docs/kernel/k1-cutover-plan.md:68` with no settled rebuild or drop decision; `issues/k1-legacy-examples-and-web.md:13-16` is an open undecided proposal)
- **Area:** 8 (Editors and web)
- **What you could do before:** `crates/web/` (8 core files, 2,391 lines + 5 integration test files, 708 lines) compiled to `wasm32-wasip1` (`cdylib`), exporting 19 `heather_*` functions (`exports.rs`) for an in-memory checking `Session` (`lib.rs`), lazy manifest module loading, trusted/verified `.hmi` image replay (`images.rs`), check interruption, `goal_at`/`type_at`, `.hthr` tutorial-world parser with anti-cheat `@introduces`/`@forbid` checking (`world.rs`), and per-level unlock inventory (`inventory.rs`). `crates/cli/src/web_bundle.rs` built the web bundle.
- **What happens today:** `crates/web/` and `web_bundle.rs` are deleted; zero crates target `wasm32-wasip1` or parse tutorial worlds.
  - Searches: (1) `grep -rnE "heather-web|heather_check_level|heather_load_world|web-bundle" crates/` → 0 hits; (2) `grep -rnE "wasm32|wasip1|cdylib|world_json" crates/` → 0 hits; (3) `grep -rnE "@introduces|@forbid|@starter|@level" crates/` → 0 hits.
- **Who used it:** Browser playground and interactive tutorial (`web/`), 5 test files in `crates/web/tests/`.
- **Why it matters:** The browser playground and interactive Natural Number Game-style tutorial cannot build or run.
- **How to get it back:** Rebuild `crates/k1-web` over `elab-v2-arena` + `k1-modules` (much smaller than legacy thanks to K1's zero-dep crates) and port `world.rs`/`inventory.rs` (size: medium–large).
- **How sure:** Certain.

### E-07 — `web/` frontend, `scripts/web-build`, and `web/library-roots.txt` stranded on master as broken shells
- **Class:** A (left behind unchanged after deleting `crates/web` and `crates/cli`, with no replacement; `.github/workflows/web.yml:42,57` silently skips the web CI job when `crates/web/Cargo.toml` is missing)
- **Area:** 8 (Editors and web)
- **What you could do before:** `scripts/web-build` compiled `heather-web` to `web/dist/heather.wasm`, bundled stdlib images from `web/library-roots.txt`, built `web/dist/` via `web/build.mjs`, and tested it with `web/test/{smoke,browser,measure}.mjs`.
- **What happens today:** All 25 files in `web/` and `scripts/web-build` are byte-for-byte identical to `legacy-final-2026-12` and fail immediately:
  - `scripts/web-build:67,88-91` calls deleted `heather-web`, deleted `heather-cli`, removed `--limits`/`--cache-dir`, and removed `heather web-bundle`.
  - `web/library-roots.txt:10-15` lists 6 paths (`lib/std/tactic/{omega,ring,linarith,simp,grind}.hthr`, `lib/std/data/sorting.hthr`): **0 of 6 exist** on `origin/master`.
  - `web/src/app.js:24-40` uses legacy `refl` and imports stale `tree-sitter-heather/syntax-inventory.json`.
  - Searches: (1) file existence check on all 6 paths in `web/library-roots.txt` → 0/6 exist; (2) `grep -rn "web-bundle" crates/` → 0 hits; (3) `grep -rn "heather-web" Cargo.toml crates/` → 0 hits.
- **Who used it:** Web playground & tutorial builds (`web/README.md`, `work/web-tutorial.md`).
- **Why it matters:** Contributors running `scripts/web-build` or `npm run build` in `web/` hit dead crates and missing paths; CI silently skips web checks.
- **How to get it back:** Rebuild alongside E-06 (`crates/k1-web`), update `web/library-roots.txt` and `scripts/web-build` (size: medium; depends on E-06).
- **How sure:** Certain.

### E-08 — Tutorial worlds (`web/worlds/*.hthr`, 5 worlds / 49 levels): 4 of 5 fail on K1 and none are tested
- **Class:** C (1/5 passes, 4/5 fail on K1) + A (deleted verification suite `crates/web/tests/worlds.rs`; `issues/k1-legacy-examples-and-web.md:11,22` is an open undecided proposal)
- **Area:** 8 (Editors and web)
- **What you could do before:** All 5 worlds (`propositions` 13 levels, `natural_numbers` 9, `multiplication` 10, `lists` 9, `programs` 8 = 49 levels) were checked end-to-end (starters, solutions, `@introduces`/`@forbid`, DAG order) by `crates/web/tests/worlds.rs`.
- **What happens today:** Byte-for-byte identical on master and completely unchecked. `propositions.hthr` is self-contained, but the other 4 fail on K1 (`issues/k1-legacy-examples-and-web.md:11`): `natural_numbers.hthr:36,64,111`, `multiplication.hthr:13,26`, `lists.hthr:15,44,109`, and `programs.hthr:16-17,62` use legacy `refl`, `sym(...)`, `rewrite ...;` statements, and bare `import natural_numbers;` / `import lists;`.
  - Searches: (1) `grep -rn "natural_numbers\|propositions\|multiplication" crates/` → 0 hits; (2) `grep -rn "web/worlds" scripts/ crates/` → 0 hits; (3) direct read of all 5 `web/worlds/*.hthr` files + `issues/k1-legacy-examples-and-web.md:11`.
- **Who used it:** New users learning Heather via the interactive tutorial.
- **Why it matters:** Almost all of the interactive onboarding curriculum is broken and unverified.
- **How to get it back:** Port the 4 `.hthr` files (`refl` → `Refl()`, `rewrite` → `by rw`, update imports) and add a `k1-cli` check test (size: small).
- **How sure:** Certain.

### E-09 — Zed extension (`editors/zed/**`) invokes deleted `heather-lsp` (and retains a pre-cutover stale grammar pin)
- **Class:** C (Tree-sitter config/queries still present for shared syntax, but LSP wiring is broken by cutover)
- **Area:** 8 (Editors and web)
- **What you could do before:** Installing `editors/zed` gave both Tree-sitter highlighting and live `heather-lsp` diagnostics/hover/goals/completions/code actions.
- **What happens today:** All 11 files in `editors/zed/` and `scripts/zed-dev-extension` are unchanged from `legacy-final-2026-12`: `editors/zed/extension.toml:9-16`, `src/lib.rs:15-18`, `README.md:12,27`, and `scripts/zed-dev-extension:59` still look for deleted `heather-lsp` and instruct `cargo install --path crates/lsp`. (Separately, `extension.toml:20` pins `rev = "94d51ba1a24aec51ad7395a489d535b8ea8a15df"`, which is 23 `tree-sitter-heather/` commits / 4,076 repo commits behind HEAD — all 23 commits were already pre-cutover.)
  - Searches: (1) `grep -rn "heather-lsp" Cargo.toml crates/` → 0 hits; (2) `ls crates/lsp` → missing; (3) confirmed in `origin/claude/editor:docs/infrastructure/editor-design.md:81`.
- **Who used it:** Zed users (`editors/zed/`).
- **Why it matters:** Zed users immediately hit an install error pointing to a deleted crate.
- **How to get it back:** Update `extension.toml` rev pin (small) and re-wire to `heather lsp` once E-01 lands (depends on E-01).
- **How sure:** Certain.

### E-10 — Syntax highlighters and Tree-sitter grammar drifted from K1 (missing 16 K1 keywords)
- **Class:** C (still highlights shared pre-K1 constructs, misses core K1 syntax used across `lib/`)
- **Area:** 8 (Editors and web)
- **What you could do before:** `tree-sitter-heather/grammar.js`, `syntax-inventory.json`, Zed `.scm` queries, VS Code `heather.tmLanguage.json`, and CodeMirror matched legacy `crates/syntax`.
- **What happens today:** All four layers are unchanged from `legacy-final-2026-12` and miss **all 16 K1 keywords** verified in `crates/syntax-v2/src/{lex.rs:21-31, parser.rs:550,611,621,2137}`:
  - `namespace` (607 `lib/` files), `Sort` (426), `generalizing` (314), `struct` (250), `where` (127), `inst` (62), `implicit` (35), `laid` (25), `owned` (11), `tactics` (6), `coinductive` (5), `var` (3), `const` (2), `corec` (1), `mutual` (1), `pub`.
  - Zed `outline.scm` and `textobjects.scm` also omit `struct`, `coinductive`, and `namespace`; VS Code `heather.tmLanguage.json` omits `pub` from modifiers (`line 161`) and still highlights retired `codata` and `refl`.
  - Searches: (1) extracted all lexical/contextual keywords from `crates/syntax-v2/src/{lex.rs,parser.rs}`; (2) programmatic check against `tree-sitter-heather/grammar.js`, `syntax-inventory.json`, `editors/zed/languages/heather/highlights.scm`, `editors/vscode/syntaxes/heather.tmLanguage.json`; (3) occurrence census across all 1,013 `lib/` files on master.
- **Who used it:** Every VS Code, Zed, and web user reading K1 `.hthr` files.
- **Why it matters:** `namespace`, `Sort`, `struct`, `generalizing`, and `where` appear in hundreds of `lib/` files and fail to parse/highlight properly in editors.
- **How to get it back:** Update `tree-sitter-heather/grammar.js`, `syntax-inventory.json`, Zed `.scm` queries, and VS Code `heather.tmLanguage.json` to match `syntax-v2` (size: small).
- **How sure:** Certain.

### E-11 — Tree-sitter verification scripts (`scripts/check-tree-sitter`, `scripts/check-tree-sitter-inventory.js`) broken
- **Class:** A (left unchanged pointing to deleted crates; not even listed in `issues/k1-legacy-scripts.md`)
- **Area:** 8 (Editors and web)
- **What you could do before:** `scripts/check-tree-sitter` checked grammar parity against `crates/syntax/src/parser.rs` and `crates/linked/generated/kinds.rs`, and ran `cargo test -p heather-syntax --test editor_corpus`.
- **What happens today:** `scripts/check-tree-sitter-inventory.js:4,11` reads deleted `crates/syntax/src/parser.rs` and `crates/linked/generated/kinds.rs`; `scripts/check-tree-sitter:48` runs deleted `heather-syntax --test editor_corpus`.
  - Searches: (1) `ls crates/syntax crates/linked` → missing; (2) `find crates/syntax-v2 -type f` → no `editor_corpus` test; (3) confirmed in `origin/claude/editor:docs/infrastructure/editor-design.md:80`.
- **Who used it:** Grammar contributors and `editors/zed/README.md`.
- **Why it matters:** Nothing catches grammar drift between `syntax-v2` and `tree-sitter-heather` (which caused E-10).
- **How to get it back:** Port `check-tree-sitter-inventory.js` to read `crates/syntax-v2/src/{lex.rs,parser.rs}` and add an `editor_corpus` check in `syntax-v2` (size: small).
- **How sure:** Certain.

### E-12 — Editor and web workstream docs (`work/release-editor.md`, `work/web-tutorial.md`) stale on master
- **Class:** A (left unchanged from `2026-12-17` in `work/queue.toml:10-12` `[inbox]`)
- **Area:** 8 (Editors and web)
- **What you could do before:** Described working `crates/lsp` and `scripts/web-build`.
- **What happens today:** `work/release-editor.md:9,15,18` still claims *"Heather's language server can already tell an editor the goal at the cursor. Zed can start the server"* and cites deleted `crates/lsp/src/main.rs`; `work/web-tutorial.md:9,15` still says *"Build with scripts/web-build --site"*.
  - Searches: direct diff and read of `work/release-editor.md`, `work/web-tutorial.md`, and `work/queue.toml:10-12`.
- **Who used it:** Contributors picking work from `work/queue.toml`.
- **Why it matters:** Misleads contributors about what is currently built.
- **How to get it back:** Update both files to reflect K1 status (size: small).
- **How sure:** Certain.

---

## Verified Present / Unchanged

- **VS Code extension basics (`editors/vscode/{package.json,language-configuration.json}`):** `.hthr` association, comment toggling, bracket matching, and shared pre-K1 lexical highlighting still work (syntax-only before and after).
- **Zed language config & Tree-sitter query sync (`editors/zed/languages/heather/{config.toml,brackets.scm}`):** Still valid and byte-identical to `tree-sitter-heather/queries/*.scm`.
- **Pure-JS tutorial gating (`web/src/progress.js`, `web/test/progress.mjs`, `web/worlds/{game.json,order.txt,propositions.hthr}`):** No WASM dependency; `propositions.hthr` is self-contained.
- **Local library review browser (`scripts/library` + `scripts/library-web.html`):** Updated for K1 syntax (unrelated to `crates/web` WASM playground).
