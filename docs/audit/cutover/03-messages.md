# Area 3: Messages

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`)
- **Ledger coverage:** 12 / 12 files (`11,105` lines, 0 unread)
- **Opponent pass:** 11 Class A/C findings challenged; **0 removed**, **2 reclassified** (`M-06`: C/E → C; `M-08`: C/F → C), **9 confirmed** (plus `M-04` Class F verified).

---

## Findings

### M-01 — Diagnostic error codes (`family/name`) and `heather explain` removed
- **Class:** A (lost by accident; no cutover document drops error codes or `heather explain`; 25 pages in `docs/diagnostics/` are left orphaned)
- **Area:** 3 (Messages)
- **What you could do before:** Every diagnostic carried a stable `family/name` code (`crates/elab/src/codes.rs:30-44`: `parse/syntax`, `conv/mismatch`, `kernel/out-of-fuel`, `elab/type-mismatch`, `resolve/unbound`, `resolve/no-instance`, plus 27 `tactic/<name>` and 20 `lint/<name>` codes), and `heather explain [<code>]` (`crates/cli/src/explain.rs`) displayed any of 25 compiled-in pages from `docs/diagnostics/` with typo suggestions.
- **What happens today:** `crates/elab-v2-arena/src/lib.rs:62-68` `Error` has only `span`, `message`, `resource`, and `shown` — no code field. `crates/k1-modules/src/files.rs:389-391` prints `{path}:{line}:{col}: error: {message}` with no `[code]`. `crates/k1-cli/src/lib.rs:106-183` has no `explain` subcommand, while all 25 files in `docs/diagnostics/` remain in the repo unreferenced (`docs/diagnostics/README.md:10-15` still names `heather explain` and deleted `crates/elab/src/codes.rs`).
  - Searches: (1) `grep -rnE "parse/syntax|conv/mismatch|elab/type-mismatch|resolve/unbound|kernel_phrase|fn code\(" crates/` → 0 diagnostic-code hits; (2) `grep -rnE "error_code|diag_code|DiagnosticCode|error\[" crates/` → 0 hits; (3) `grep -rnE "\"explain\"|explain_code|docs/diagnostics" crates/` → 0 hits.
- **Who used it:** `crates/elab/src/codes.rs` (3 unit tests), `crates/cli/src/explain.rs`, `crates/cli/tests/explain.rs` (4 tests), 25 `docs/diagnostics/*.md` pages, JSON event consumers.
- **Why it matters:** Scripts, editors, and contributors cannot match errors stably without parsing English prose, and 25 shipped diagnostic docs are now dead weight.
- **How to get it back:** Rebuild — add an `ErrorKind` / code enum on `elab-v2-arena::Error` and wire `heather explain` to `docs/diagnostics/` (size: medium; depends on deciding K1 code taxonomy).
- **How sure:** Certain.

### M-02 — Warning and lint engine (20 lints, `--review`, mechanical `LintFix` autofixes) removed
- **Class:** A (lost by accident; no cutover document decides to drop lints; `issues/lint-roadmap.md:3` and 10+ `issues/lint-*.md` remain open)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/lint.rs:99-118` ran 20 named lints (`unreachable-match-arm`, `match-function-application`, `stdlib-unicode-spelling`, `nested-call`, `unused-pattern-binder`, `operator-fallback`, `redundant-match-motive`, `manual-list-construction`, `recursion-by-measure`, `recursion-meaning`, `inexact-literal`, `tactic-report`, `numeral-default-carrier`, `redundant-false-elim`, `nested-rewrite`, `j-rewrite`, `redundant-cong-fn`, `redundant-eq-combinator`, `redundant-match-convoy`, `unused-import`), 5 `--review` semantic lints, and comment-safe `LintFix` autofixes (`crates/elab/src/diagnostics.rs:127-152`).
- **What happens today:** Zero non-fatal warning or lint channel exists across `syntax-v2`, `elab-v2-arena`, `k1-modules`, and `k1-cli`; every diagnostic is a fatal `Err`. No unreachable-arm, unused-binder, or style warnings are emitted.
  - Searches: (1) `grep -rnE "\bLint\b|\bLintFix\b|\bLintProfile\b|\bWarning\b|struct Warning|enum Lint" crates/` → 0 hits; (2) `grep -rnE "warning:|--review|--fix|unused.import|unused.variable|unused.binder|unreachable.arm" crates/` → 0 hits; (3) `grep -rnE "is not used|write \`_\`|redundant|unused import" crates/` → 0 diagnostic hits.
- **Who used it:** 55 module-prefix references in `crates/elab/src/lint.rs`, 45 tests in `crates/elab/tests/warnings.rs`, `heather check --review`, `heather fix`.
- **Why it matters:** Contributors lose automated feedback on unused binders, dead match arms, redundant proofs, and mechanical fixes (`heather fix`).
- **How to get it back:** Rebuild — add a non-fatal warning sink on `Module` / `k1-modules` and port high-value lints first (size: large; depends on warning channel in `k1-modules` and `k1-cli`).
- **How sure:** Certain.

### M-03 — Semantic unused-import detection and `heather explain-import` removed
- **Class:** A (lost by accident; no cutover document decides to drop unused-import linting or `explain-import`)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/import_usage.rs` (1,632 lines) tracked rollback-safe `UsageEvent`s (`Name`, `Instance`, `Evidence`, `Designation`, `Registered`, `Feature`), emitted diamond-safe `Lint::UnusedImport` warnings with mechanical `LintFix` edits (whole line, `::{...}` list, individual name), and fed `heather explain-import` (`crates/cli/src/explain_import.rs`) in human prose and JSON.
- **What happens today:** `k1-modules` tracks import reads internally for lazy slot hydration and cache receipts only (`lazy.rs`, `registry.rs`), but emits no unused-import warning and provides no `explain-import` query.
  - Searches: (1) `grep -rnE "ImportUsage|ImportExplanation|explain-import|explain_import|unused_import" crates/` → 0 hits; (2) `grep -rnE "import_usage|used_imports|unused.*import|import.*unused" crates/` → 0 diagnostic hits; (3) `grep -rnE "no semantic contribution|safe to remove|names resolved|import selection" crates/` → 0 hits.
- **Who used it:** 17 tests in `crates/elab/tests/import_lint.rs`, 5 unit tests in `crates/cli/src/explain_import.rs`, `crates/lsp/src/{import_hover.rs,code_actions.rs}`, and every `lib/` module cleanup.
- **Why it matters:** Dead imports accumulate silently, inflating module dependency graphs and cache invalidation cones without any tool to diagnose why an import is needed.
- **How to get it back:** Rebuild on top of `k1-modules`' existing `lazy.rs` read tracking + `RegistryReads` (size: medium; depends on warning channel from M-02).
- **How sure:** Certain.

### M-04 — Editor info tree (`InfoTree`, `goal_at`, `type_at`) missing on master; design notes only on `origin/claude/editor`
- **Class:** F (being designed on `origin/claude/editor` commit `431efaa7c`; 0 code implemented yet)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/info.rs` (262 lines) recorded rollback-safe `InfoKind::{Expected, Inferred, Scope}` per source span and answered `goal_at(items, pos)` and `type_at(items, pos)` for LSP hover/infoview and the web playground.
- **What happens today:** Absent on `origin/master`. On `origin/claude/editor` (`431efaa7c`), `docs/infrastructure/editor-design.md` (83 lines; *"Nothing here is built, measured or decided"*) sketches capturing notes at `check_at`/`infer_open`/`block.rs`. Nothing is built yet.
  - Searches: (1) `grep -rnE "InfoItem|InfoKind|goal_at|type_at" crates/` → 0 diagnostic hits; (2) `grep -rnE "info_tree|\bhover\b|cursor_goal" crates/` → 0 hits; (3) `grep -rnE "what the elaborator knew|goal at a cursor" crates/` → 0 hits.
- **Who used it:** `crates/lsp`, `crates/web`, 15 references in `crates/elab/tests/` and `crates/web/tests/info.rs`.
- **Why it matters:** Hover types, cursor goal views, and receiver completions all depend on span-indexed elaboration info.
- **How to get it back:** Rebuild — implement the info recorder sketched on `origin/claude/editor` in `elab-v2-arena` (size: medium; depends on `check_at`/`infer_open` hooks).
- **How sure:** Certain.

### M-05 — Axiom provenance degraded from per-declaration transitive shortest-path graph to a flat module-wide AST list
- **Class:** C (partly there, substantially weaker)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/provenance.rs:29-43` built a per-declaration dependency graph (`AxiomReport`, `AxiomUse { axiom, kind, path }`) answering which axioms any declaration transitively depends on with the **deterministic shortest dependency path** (`target -> d1 -> ... -> axiom`), plus `tainted()` listing, while allowing unused axioms in a file (`docs/kernel/axiom-provenance-design.md:62-63`).
- **What happens today:** `crates/k1-modules/src/lib.rs:42-59` (`Declared::axioms`) only scans the parsed AST for `Item::Axiom` per file; `crates/k1-modules/src/receipt.rs:58` collapses that to `assumes: bool`; `crates/k1-cli/src/check.rs:89,110-111,131-138` prints a flat combined axiom list and `--deny-axioms` rejects any file in the closure that declares even an unused axiom. `k1-modules/src/reference.rs:80` and `k1-arena/src/replay.rs:41` return only a bare integer count.
  - Searches: (1) `grep -rnE "Provenance|AxiomReport|AxiomUse|AssumptionKind" crates/` → 0 hits; (2) `grep -rnE "axiom_path|axiom_deps|depends_on_axiom|axiom.*chain" crates/` → 0 hits; (3) `grep -rnE "shortest path|forbidden axiom|assumes" crates/` → only `k1-cli/src/check.rs:137` and `k1-modules/src/receipt.rs:58`.
- **Who used it:** `crates/elab/tests/axiom_provenance.rs` (8 tests), `heather axioms <target>`, `heather check --deny-axioms`.
- **Why it matters:** When an axiom sneaks into a proof, you cannot ask which theorem depends on it or trace the shortest chain of lemmas leading to the axiom.
- **How to get it back:** Rebuild over K1's checked `Const(id)` dependency graph in `k1-modules` (size: small–medium; `reference.rs:76-95` already walks `mentions()` for unfinished proofs).
- **How sure:** Certain.

### M-06 — Type-mismatch and kernel-refusal diagnostics lost sub-diffs, implicit-slot provenance, general opaque hints, 8x-fuel falsification retry, and kernel refusal location
- **Class:** C (partly there, weaker; opponent pass disproved the `on_demand()` user-visibility sub-claim because `k1-modules` falls back to `compile_full` on error)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/mismatch_notes.rs` (747 lines) and `crates/elab/src/refusals.rs` (530 lines) provided:
  1. `differing_middle` (`mismatch_notes.rs:696-722`): exact differing substring inside long types (`which differs at '99' against '100'`).
  2. `slot_clash_note` (`mismatch_notes.rs:284-319`): implicit-parameter provenance (`'A' was inferred as 'Nat' from an earlier argument, and this argument's type would make it 'Bool'`).
  3. `check_sides` (`mismatch_notes.rs:237-273`): dual alias + unfolding display (`'Inner()' unfolds to '...'`).
  4. `opaque_stuck_note` (`mismatch_notes.rs:647-677`): identifies stuck eliminations on any opaque `theorem`/`axiom` and advises `fn`.
  5. `REFUSAL_FUEL_FACTOR = 8` (`refusals.rs:24,183-214`) + `fuel_note`: retries at 8x budget on `OutOfFuel` to distinguish a false claim from an expensive proof.
  6. `kernel::typing::locate_refusal` (`refusals.rs:235-380`): locates the exact refused subterm with inferred/expected types when the elaborator missed the mismatch.
  7. `kept_field`, `refused_decide`, and `refused_trivial` notes.
- **What happens today:** `crates/elab-v2-arena/src/tactics.rs:199-238` (`mismatch`, `unequal`) prints `expected:` / `found:` (with a nice `format_both` improvement that expands hidden arguments when both print identically) and `computed()` values for `Refl()`, plus one hardcoded hint for `Nat *` (`tactics.rs:217-220`). `crates/elab-v2-arena/src/lib.rs:615-630` (`explain`) re-elaborates on kernel rejection; if that still fails silently, it falls back to bare `"K1 rejected declaration"` (`lib.rs:626-628,832`) with no subterm or types. None of the 7 capabilities above exist. (Note: although `explain` and `mismatch` bail out when `on_demand()` is true, `k1-modules/src/lib.rs:1116-1126` and `lazy.rs:598-602` retry via `compile_full`, so users still get `mismatch`/`explain` in `heather check`.)
  - Searches: (1) `grep -rnE "differing_middle|slot_clash|opaque_stuck|locate_refusal|KernelSite|REFUSAL_FUEL_FACTOR|refused_decide|kept_field" crates/` → 0 hits; (2) `grep -rnE "diff_strings|subdiff|inferred from an earlier|times the budget|differs at" crates/` → 0 diagnostic hits; (3) `grep -rnE "K1 rejected|fn explain\(|fn mismatch\(|fn unequal\(" crates/elab-v2-arena/src/` → only `lib.rs:615,832` and `tactics.rs:199,208`.
- **Who used it:** 25 tests in `crates/elab/tests/check_reports_mismatch.rs`, 9 tests in `crates/elab/tests/check_diagnostics.rs`, and every failed proof/typecheck.
- **Why it matters:** On long dependent types or opaque-theorem mistakes, users see two huge types with no pointer to where they diverge or which earlier argument fixed an implicit parameter.
- **How to get it back:** Port `differing_middle`, `opaque_stuck_note`, and `slot_clash_note` into `elab-v2-arena` (size: small–medium for sub-diff and opaque note; medium for slot provenance and kernel refusal location).
- **How sure:** Certain.

### M-07 — Instance resolution failure prints bare `"no instance"` with no goal type or search trace
- **Class:** C (severely degraded)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/diagnostics.rs:36-41` `ElabError::Resolution { goal, span, trace }` printed `"no instance for \`{goal}\` — the search:{trace}"` showing the exact class goal and every candidate tried with its rejection reason.
- **What happens today:** `crates/elab-v2-arena/src/instance.rs:266,277,338` returns bare `Err("no instance".into())` or `Err("non-decreasing instance search".into())`, propagated verbatim at all general `[inst]` sites (`lib.rs:749`, `decreases.rs:516,538`, `tactics.rs:80,377,440`, `nominal.rs:727`, pinned in `crates/elab-v2-arena/tests/data_programs.rs:160,252,564`). Only two specialized callers (`condition.rs:310-314` for `Decide`, `operators.rs:102-105,252-253,272-273,373` for operators) format a goal message — and none show a candidate search trace.
  - Searches: (1) `grep -rnE "TraceLine|render_trace|no instance for" crates/` → 0 hits; (2) `grep -rnE "\"no instance\"|non-decreasing instance|instance_trace" crates/` → only `instance.rs:266,277,338` and 4 test assertions; (3) `grep -rnE "the search:|tried.*instance|candidate.*failed" crates/` → 0 diagnostic hits.
- **Who used it:** Every typeclass-heavy module (`lib/std/algebra`, `analysis`, `data`, `num`, 113 `instance` files at tag).
- **Why it matters:** Seeing `error: no instance` in a generic algebra proof forces the author to guess which class, which carrier, and why an instance in scope did not match.
- **How to get it back:** Rebuild — format the printed goal at `Elab::resolve` and record candidate attempts on failure in `instance.rs` (size: small).
- **How sure:** Certain.

### M-08 — Unsolved-goal reporting aborts on the first hole instead of listing all open goals
- **Class:** C (partly there, weaker; opponent pass confirmed `origin/claude/design-goals` does NOT restore multi-`?goal`/`_` reporting across a declaration)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/diagnostics.rs:31-35` `ElabError::UnsolvedGoals { decl, goals: Vec<GoalReport> }` reported every open hole in a declaration together with its name, statement, span, local context, origin, and `on ?name := proof;` discharge instructions.
- **What happens today:** `crates/elab-v2-arena/src/lib.rs:1397,1823` and `tactics.rs:175-196` return `Err` immediately on the first `?goal` or `_` hole. (A single `apply` call can list its own subgoals at `tactics.rs:355-370`, and `scope.rs:556-578` joins coupled missing arguments in one group, but multiple holes across a declaration stop at the first.) Tracked in `docs/library/surface-plan.md:79` (*"Named goals filled later, and tactics over every goal | open, lost in the move to K1"*); `origin/claude/design-goals:docs/language/working-on-goals-design.md:19` proposes keeping `?name` read-only.
  - Searches: (1) `grep -rnE "UnsolvedGoals|GoalReport|GoalSource|discharge each with" crates/` → 0 hits; (2) `grep -rnE "report_goal|defer_goal|unsolved hole|open_goals" crates/` → single-error returns in `tactics.rs:175-196`, `lib.rs:1397,1823`; (3) `grep -rnE "fn extend_tree|fn check_files|fn build_files" crates/` → all return single-error `Result`.
- **Who used it:** 38 tests in `crates/elab/tests/goal_holes.rs`, interactive proof authoring.
- **Why it matters:** Authors sketching a proof with several holes only see the first goal per run instead of the full list of subgoals.
- **How to get it back:** Rebuild — collect hole reports in a `Vec` on `Elab` and return them together at declaration end (size: small–medium).
- **How sure:** Certain.

### M-09 — CLI diagnostic output lost multi-error collection, JSON errors on failure, ANSI colors, and line-numbered gutter snippets
- **Class:** C (partly there, weaker)
- **Area:** 3 (Messages)
- **What you could do before:** Legacy `crates/elab` + `crates/cli/src/{report.rs,color.rs}` collected multiple errors per file/run (deduplicating repeated spans), emitted structured JSONL per diagnostic (`id`, `severity`, `code`, `file`, `line`, `col`, `message`, `rendered`), offered `--format short` and `--goals`, rendered rustc-style line-numbered gutter snippets (`crates/elab/src/lib.rs:468-503`), and colored output on terminals respecting `NO_COLOR` and `TERM=dumb`.
- **What happens today:**
  - `syntax-v2` recovers and collects multiple parse errors in `ast.errors`, but every consumer (`k1-cli/src/lib.rs:206`, `k1-modules/src/files.rs:171,249-260`, `k1-modules/src/lib.rs:256`) reports only `ast.errors.first()`; elaboration stops on the first failing declaration (`k1-cli/src/help.rs:52`: *"The first error is printed"*).
  - `check --json`, `replay --json`, and `verify-cert --json` (`k1-cli/src/check.rs:73,108-113`, `replay.rs:21-35`, `build/owned.rs:139-143`) print JSON only on success and plain text to stderr on error.
  - Zero ANSI styling or `NO_COLOR` support (`watch.rs:37` only emits `\x1b[2J\x1b[H`).
  - `k1-modules/src/files.rs:372-392` prints `{path}:{line}:{col}: error: {message}\n{text}\n{pad}^^^` with no line-number gutter.
  - Searches: (1) `grep -rnE "NO_COLOR|is_terminal|IsTerminal|render_snippet" crates/` → only `watch.rs:3,37`; (2) `grep -rnE "\bansi\b|--color|colorize|tty" crates/` → 0 color hits; (3) `grep -rnE "ast\.errors" crates/` → all callers take `.first()` or `.remove(0)`.
- **Who used it:** Every CLI user, CI/agent JSON parsers, `crates/cli/src/color.rs` (4 unit tests).
- **Why it matters:** Refactoring a module requires fixing one error per compile cycle, and tooling using `--json` gets unstructured text whenever a check fails.
- **How to get it back:** Rebuild — iterate all `ast.errors`, emit JSON error objects in `k1-cli` when `--json` is set, add gutter + `NO_COLOR`-aware ANSI renderer (size: small for parse errors/JSON/color; medium for multi-decl elaboration recovery).
- **How sure:** Certain.

### M-10 — Generic WHNF value pretty-printer (`shown.rs` / `heather eval`) lost
- **Class:** A (lost by accident; no cutover document decides to drop `shown.rs` or `eval`; `projects-and-packaging-design.md:250` only notes "`run` covers part of `eval`")
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/shown.rs:1-28` evaluated any closed top-level term in WHNF with a node budget and `…` cutoff, rendering arbitrary inductive constructors `C(a, b)`, named record fields `R(f := a)`, `Nat`, `List` `[a, b]`, `String` `"..."`, `Char` `'a'`, `BitVec` `104u8`, and `<function>`.
- **What happens today:** No `heather eval` or WHNF value printer exists. `crates/k1-cli/src/run.rs:31,64-78` compiles via C99 and supports only `U64`, `Bool`, and `U64Slice` (rejecting `AbiType::Value` arguments); `crates/k1-codegen/src/eval.rs:4-15` has only `#[derive(Debug)]`.
  - Searches: (1) `grep -rnE "show_global|\"eval\"|eval_global" crates/` → 0 hits; (2) `grep -rnE "AbiType::Value|print_value|format_value|show_value" crates/` → only `run.rs:16,33` and `c99/exports.rs` (no printer); (3) `grep -rnE "numeral past 64|<function>|evaluation ran out" crates/` → 0 hits.
- **Who used it:** `heather eval`, 5 `show_global` references across `crates/elab` and `crates/cli`.
- **Why it matters:** Users cannot inspect the evaluated output of functions returning structs, options, strings, or custom inductives without writing C glue or encoding them as `Nat`.
- **How to get it back:** Rebuild a bounded WHNF value printer over `k1-arena` + `elab-v2-arena/src/print.rs` and expose via `heather eval` or `heather run` (size: small–medium).
- **How sure:** Certain.

### M-11 — Term/type printer (`print.rs`) still uses pre-pass spellings and lacks deferred-argument rough-parameter-type preview
- **Class:** B (old spellings: `docs/library/surface-plan.md:85`, *"Goals print in the spelling we write | after the formatter pass | [[one-spelling-pass]]"*) + C (missing deferred-argument rough parameter preview)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/elab/src/display.rs:69-86` (`display_deferred_argument`) printed `\nselected callee: '...'; rough parameter types: 'p: ...'` with `?param` placeholders when a deferred argument failed under open implicits; `display.rs` printed `=`, `λ`, `→`, `True`/`False`.
- **What happens today:** `crates/elab-v2-arena/src/print.rs` is a strong K1 replacement (including `format_both`, `plainer.rs`, and `read_back.rs`), but:
  1. **Class B:** Still prints `Unit` (`print.rs:261`), `Empty` (`:262`), `==` (`:266`), `->` (`:369,375`), `|x|` (`:394,407`), and `let _ =` (`:1022,1031`).
  2. **Class C:** `crates/elab-v2-arena/src/lib.rs:1239-1244,1346-1367` (`postpone`/`settle`) returns the raw speculative error without showing the qualified callee or rough parameter types with `?param` placeholders (`issues/deferred-argument-diagnostic-show-rough-type.md:72-75`).
  - Searches: (1) `grep -rnE "deferred_argument|rough_type|rough parameter" crates/elab-v2-arena/src/` → 0 hits; (2) `grep -rnE "selected callee|rough parameter" crates/` → 0 hits; (3) direct inspection of `print.rs:261-266,369-407` and `lib.rs:1239-1367`.
- **Who used it:** 9 tests in `crates/elab/tests/display_surface.rs`, 4 unit tests in `display.rs`, all type-mismatch/goal diagnostics.
- **Why it matters:** Printing old syntax confuses users learning the settled spelling, and deferred argument failures hide which parameter type the call expected.
- **How to get it back:** Finish `one-spelling-pass` for `print.rs` (small) and port rough-type formatting to `postpone`/`settle` (small).
- **How sure:** Certain.

### M-12 — "Did you mean" suggestions missing for CLI flags and unbound `.hthr` user identifiers/fields/constructors
- **Class:** C (partly present; regressed on CLI flags, still absent for `.hthr` user names)
- **Area:** 3 (Messages)
- **What you could do before:** `crates/cli/src/args/mod.rs:1428,1452` suggested nearest flags, commands, `-Z` switches, `--trace` channels, `explain` codes, and `heather.toml` keys; `crates/elab/src/dispatch/member.rs:1245` hinted when a method missed `self`. (Legacy `crates/elab` also lacked general edit-distance suggestions for unbound `.hthr` names.)
- **What happens today:** `crates/k1-modules/src/files.rs:134` `nearest()` works for import paths (`files.rs:92-101`), CLI commands (`help.rs:164-166`), `heather.toml` keys (`project.rs:153-157`), and `build`/`run` export names (`build.rs:65-68`), and `primitive.rs:25-33` suggests exact case-insensitive matches for 25 builtins plus `MkFoo -> Foo::mk` and `refl -> Refl()`. Missing:
  - CLI flags: `crates/k1-cli/src/args.rs:31` (`"unknown option {key}"`) and `build/owned.rs:47` (`"unexpected option {flag}"`) give no suggestion.
  - Unbound `.hthr` user identifiers, selective imports, constructors, and record/struct fields (`primitive.rs:14-35`, `lend.rs:634,664`, `k1-modules/src/lib.rs:966`, `surface.rs:319-320,394`, `nominal.rs:2702,2821`).
  - Searches: (1) `grep -rnE "nearest|Did you mean|did you mean" crates/` → only `files.rs`, `project.rs`, `build.rs`, `help.rs`, `primitive.rs`, and CLI tests; (2) direct read of `args.rs:30-32`; (3) direct read of `names.rs` and `primitive.rs:14-35`.
- **Who used it:** Every CLI and `.hthr` author making a typo.
- **Why it matters:** `files::nearest` already exists; wiring it to CLI flags and in-scope names/fields is tiny work with immediate daily value.
- **How to get it back:** Port/wire `nearest` into `k1-cli/src/args.rs` and `elab-v2-arena` name/field lookup (size: small).
- **How sure:** Certain.

---

## Verified Present / Improved on `origin/master`

- **Surface printer (`print.rs`, `plainer.rs`, `read_back.rs`):** `format_both` (`print.rs:116-129`) automatically reveals hidden arguments whenever `expected` and `found` would display identically (strictly better than legacy's `"displays the same"` note). `plainer.rs` chooses order-independent plainer shared aliases. `read_back.rs` verifies round-trip printing across `lib/`.
- **Proof-from-scope failure diagnostics (`scope.rs:540-610`):** Names callee and needed proposition, lists up to 5 related hypotheses, flags ambiguous fits, and embeds `omega` counterexamples.
- **Tactic and lending diagnostics (`crates/k1-cli/tests/diagnostics.rs`):** Crisp span-accurate plain-English errors for `omega` counterexamples, `ring` residual polynomials, `linarith` scope lists, `calc` endpoints, `&mut` lending, `decreases`, and loops.
- **Import/visibility/ambiguity messages (`k1-modules/src/files.rs`, `elab-v2-arena/src/names.rs`):** Damerau–Levenshtein `nearest()` on missing imports, cycle chains, private/unexported hints, and ambiguity listings naming declaring modules.
- **Resource-limit vs rejection distinction (`elab-v2-arena/src/lib.rs:79-93`):** Explicitly states `Fuel`/`Depth`/`Overflow` did not prove the declaration wrong.
- **Superseded DeLaM internals (Class D, no loss):** Legacy `crates/elab/src/readback.rs` (NbE readback for DeLaM W/Wf/IWf) and `crates/elab/src/spelling.rs` (DeLaM `@`-spelling reader, not typo suggestions) are cleanly superseded by K1's nominal kernel (`docs/kernel/k1-cutover-plan.md:5-6`).
