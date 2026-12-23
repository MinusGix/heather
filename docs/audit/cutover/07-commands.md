# Area 7: Commands

- **Before:** `legacy-final-2026-12` (`c2f4c5bd9c2843968b07a53b431d6c911b559959`)
- **After:** `origin/master` (`39bdada8724676dc062f6c8f508e2fd1701de959`; note commit `4f56c441b` one commit later deleted the unread `.heather/config.toml`)
- **Ledger coverage:** 52 / 52 files (`58,652` lines, 0 unread)
- **Opponent pass:** 19 findings challenged; **0 removed**, **8 reclassified** (`C-02`: A/E → A; `C-03`: A → E; `C-09`: C/A → E; `C-10`: C/A → A + E; `C-12`: C/A/B/D → C/B/E/A; `C-13`: D/B/C → D/C; `C-16`: C/D/A → E/A; `C-19`: C/D/A → B/A), **11 confirmed** with exact line corrections.

---

## Findings

### C-01 — CLI front door lost `help --json`, help topics, `--flag=value`, flag typo suggestions, `-h` summary, and `heather version`
- **Class:** C (partly there, weaker)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/args/{spec.rs,mod.rs,help.rs,json.rs}` provided `heather help --json [cmd]` (`heather-cli-spec/1`), 7 help topics (`agents`, `env`, `limits`, `profiles`, `-Z`, `--trace`, `config`), short `-h` vs full `--help`, `--flag=value` and `-L<dir>` attached syntax (`args/mod.rs:1322-1356`), bare `heather version`, and Damerau–Levenshtein typo + cross-command hints for unknown flags (`args/mod.rs:1417-1435`).
- **What happens today:** `crates/k1-cli/src/args.rs:24-32` matches keys verbatim with no `split_once('=')` (so `--root=lib`, `--opt=3`, `--fuel=100` fail with `unknown option --root=lib`) and prints bare `unknown option {key}` with no typo suggestion (`nearest()` is wired only for commands, `heather.toml` keys, imports, and exports). `crates/k1-cli/src/lib.rs:79-96` has no `help --json`, no help topics, no `-h` vs `--help` distinction, and rejects bare `heather version`.
  - Searches: (1) `git grep -nE 'spec_json|heather-cli-spec|help --json' -- crates/` → 0 hits; (2) `git grep -nE 'TOPICS|cli/unknown-flag|unknown option' -- crates/` → `args.rs:31` only; (3) `git grep -nE 'help agents|Did you mean' -- crates/` → 0 flag suggestions or topics.
- **Who used it:** Every CLI user and agent/automation script (`issues/cli-frontend-redesign.md` remains `status: open`).
- **Why it matters:** `--flag=value` is standard Unix muscle memory, and flag typos give no hint even though `nearest()` is already in the crate.
- **How to get it back:** Add `split_once('=')`, `nearest()` on flags, `version` alias, and `help --json` to `crates/k1-cli/src/{args.rs,help.rs,lib.rs}` (size: small).
- **How sure:** Certain.

### C-02 — Workspace and user config files (`.heather/config.toml`, `~/.heather/config.toml`) no longer read
- **Class:** A (lost by accident; neither `projects-and-packaging-design.md` nor `cli-design.md` drops `.heather/config.toml`; at `39bdada87` `.heather/config.toml` still sat at repo root claiming `limits = "dev"`, and was later deleted in `4f56c441b`)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/config.rs` read `.heather/config.toml` upward from `cwd` (`[paths]`, `[defaults]`, `[profile.*]`, `[runs]`, `[x]`) and `~/.heather/config.toml` (`[defaults] format`), rejecting verdict-weakening keys.
- **What happens today:** `crates/k1-cli` reads only per-project `heather.toml` (`[package]` and `[build]` in `project.rs:88-90`) and never reads `.heather/config.toml` or `~/.heather/config.toml` (`CLAUDE.md:50-52`).
  - Searches: (1) `git grep -nE 'config\.toml|\.heather/' -- crates/` → 0 hits; (2) `git grep -nE 'BUILTIN_PROFILES|runs_keep|user_file' -- crates/` → 0 hits; (3) `git grep -nE '\[defaults\]|\[profile\.' -- crates/` → 0 hits.
- **Who used it:** Workspace-level settings in this repo (`.heather/config.toml`, 39 lines at `39bdada87`).
- **Why it matters:** Repositories cannot set default limits, profiles, or formatting preferences outside `heather.toml`.
- **How to get it back:** Rebuild workspace config loading in `k1-cli` or leave if `heather.toml` + CI flags suffice (size: small–medium).
- **How sure:** Certain.

### C-03 — In-process `--limits` / `setrlimit` / signal rails replaced by external `scripts/capped`; exit codes collapsed to `0` and `1`
- **Class:** E (replaced by `scripts/capped:1-18`, documented in `CLAUDE.md:48-56`; distinct exit codes and signal handlers have no replacement)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/{limits.rs,rails.rs}` enforced `--limits dev|off|memory=...|cpu=...|core=...` and `HEATHER_LIMITS` via `setrlimit`, caught `SIGXCPU`/`SIGABRT`/`SIGINT` to print `error[rail/cpu]` / `error[rail/memory]` naming the active declaration, and returned distinct exit codes (`0` ok, `1` diagnostics, `2` usage/I/O, `3` rail, `4` panic, `130` SIGINT, `141` SIGPIPE).
- **What happens today:** `crates/k1-cli/src/lib.rs:1,53-71` has `#![forbid(unsafe_code)]`, zero `--limits`/`HEATHER_LIMITS`/`setrlimit`/signal handling, and only `ExitCode::SUCCESS` (`0`) and `ExitCode::FAILURE` (`1`). `scripts/capped` applies `ulimit -v/-t/-c` externally — killing the process silently without naming the active declaration or printing a recovery command, and working only when invoked through the repo script.
  - Searches: (1) `git grep -nE '--limits|HEATHER_LIMITS|setrlimit|RLIMIT_' -- crates/` → 0 hits; (2) `git grep -nE 'ExitCode::from|rail/cpu|SIGXCPU' -- crates/` → 0 hits; (3) `git grep -nE 'internal/panic|broken_pipe' -- crates/` → 0 hits in `k1-cli`.
- **Who used it:** Every CLI invocation and CI/agent safety rail (`CLAUDE.md:45-56`).
- **Why it matters:** Installed users outside the repo have no `scripts/capped`, scripts cannot distinguish usage errors (`2`) from proof failures (`1`), and OOM/timeout kills give no hint which declaration blew up.
- **How to get it back:** Return exit code `2` on usage/I/O errors (small); decide whether to keep `scripts/capped` or restore an isolated `--limits` child/rlimit layer (medium).
- **How sure:** Certain.

### C-04 — Streaming JSONL events (`--format human|short|json`), JSON errors, `--max-output`, `--all-warnings`, and ANSI color lost
- **Class:** C (partly there: summary `--json` exists on success)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/{report.rs,color.rs}` supported `--format human|short|json`, streaming JSONL events (`docs/infrastructure/check-events.schema.json`), `--max-output`, `--all-warnings`, assurance headlines (`ok (cache)`), and `NO_COLOR`/`TERM=dumb`-aware ANSI coloring.
- **What happens today:** `crates/k1-cli/src/check.rs:71,108-114` emits a single summary JSON object on success only and plain text to stderr on error; `docs/infrastructure/check-events.schema.json` (213 lines) is orphaned; `--format short`, `--max-output`, `--all-warnings`, ANSI color, and `NO_COLOR`/`TERM=dumb` are absent (`watch.rs:37` emits raw `\x1b[2J\x1b[H` checking only `is_terminal()`).
  - Searches: (1) `git grep -nE '--format|--max-output|--all-warnings|heather-events' -- crates/` → 0 hits; (2) `git grep -nE 'NO_COLOR|\bTERM\b|1;31' -- crates/` → 0 hits; (3) `git grep -nE 'hidden_warnings|EVENTS_VERSION' -- crates/` → 0 hits.
- **Who used it:** CI/agent JSON parsers, terminal users, `crates/cli/tests/events.rs`.
- **Why it matters:** Tools passing `--json` receive unstructured stderr whenever a check fails, and terminal output loses color/filtering controls.
- **How to get it back:** Emit JSON error objects on `--json` failure (small); add `--format short` / `NO_COLOR`-aware color (small–medium).
- **How sure:** Certain.

### C-05 — Run records (`target/heather/runs/`), `heather show`, target selectors (`@failed`, `@changed`, `file:line`, `module::decl`), scratch checks (`-e`, `-`, `--import`), `--plan`, and `-P` profiles missing
- **Class:** A (lost by accident; `docs/infrastructure/projects-and-packaging-design.md:261` says *"Not part of this. See cli-design.md"*, scoping them out of the projects doc rather than dropping them)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/{runs.rs,show.rs,targets.rs,main.rs}` recorded runs under `target/heather/runs/`, let users inspect them via `heather show [run:last#goals|#timings]`, selected targets by `module`, `module::decl`, `file:line`, `@failed`, or `@changed`, checked inline snippets (`check -e '<src>' --import m` or stdin `-`), forecast cost (`--plan`), and expanded `-P` profiles.
- **What happens today:** `crates/k1-cli` accepts only file/directory paths (or zero paths inside a project; `module::fn` exists only for `build`/`run`). None of run records, `show`, `@failed`/`@changed`/`file:line`, `-e`/`-`/`--import`, `--plan`, or `-P` profiles exist.
  - Searches: (1) `git grep -nE 'target/heather/runs|run:last|@failed|@changed' -- crates/` → 0 hits; (2) `git grep -nE 'scratch_input|--import|--plan' -- crates/` → 0 hits; (3) `git grep -nE 'events\.jsonl|unknown-run' -- crates/` → 0 hits.
- **Who used it:** Iterative proof debugging (`@failed`, `-e`), agent workflows (`show`).
- **Why it matters:** Testing a one-line lemma requires creating a temporary file, and re-running only previously failed files (`@failed`) is gone.
- **How to get it back:** Rebuild `-e`/`-` scratch checking first (small); rebuild `@failed`/`@changed`/run records if still wanted (medium–large).
- **How sure:** Certain.

### C-06 — `heather explain [<code>]` missing, leaving 25 orphaned files in `docs/diagnostics/`
- **Class:** A (no drop decision; `projects-and-packaging-design.md:261` scopes it out, not dropped)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/explain.rs` embedded 25 pages from `docs/diagnostics/` and served `heather explain [<code>]` with nearest-code suggestions.
- **What happens today:** No `explain` command in `crates/k1-cli/src/lib.rs:106-182`; all 25 files in `docs/diagnostics/` sit unreferenced in the repo.
  - Searches: (1) `git grep -nE 'docs/diagnostics|unknown-code|CHECK_CODES' -- crates/` → 0 hits; (2) `git grep -nE '"explain"' -- crates/` → 0 hits; (3) `find docs/diagnostics -type f | wc -l` → `25`.
- **Who used it:** Users looking up diagnostic codes (`crates/cli/tests/explain.rs`).
- **Why it matters:** Cross-references M-01; 25 maintained help pages are unreachable from the CLI.
- **How to get it back:** Rebuild alongside M-01 error codes (size: small once codes exist).
- **How sure:** Certain.

### C-07 — `heather fix` (`--dry-run`, `--diff`), `--review`, and `--meaning-check` missing
- **Class:** A (no drop decision; `issues/lint-mechanical-fix-mode.md` remains `status: open` and `projects-and-packaging-design.md:421,435,454` still references `heather fix`)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/{fix.rs,diff.rs}` ran `heather fix` (applying `LintFix` edits across up to 6 passes with atomic rollback if re-check failed, `--dry-run`, `--diff`), `--review` semantic lints, and `--meaning-check`.
- **What happens today:** None exist in `crates/k1-cli/src/lib.rs:103-182`.
  - Searches: (1) `git grep -nE '"fix"|--fix|--diff|LintFix' -- crates/` → 0 hits; (2) `git grep -nE '--review|--meaning-check|apply_fixes' -- crates/` → 0 hits; (3) `git grep -nE 'nothing to fix|re-checked ok' -- crates/` → 0 hits.
- **Who used it:** Automated cleanup of unused imports and linted proofs (`crates/cli/tests/fix.rs`).
- **Why it matters:** Mechanical lint fixes cannot be applied automatically.
- **How to get it back:** Rebuild on top of M-02/M-03 lint fixes (size: medium).
- **How sure:** Certain.

### C-08 — Inspection commands `goals`, `obligations`, `axioms`, and `explain-import` missing
- **Class:** A (no doc drops any of the four)
- **Area:** 7 (Commands)
- **What you could do before:** `heather goals` (structured open goals list), `heather obligations` (obligation-bearing fields), `heather axioms <decl>` (shortest transitive axiom dependency paths), and `heather explain-import <file> [mod]` (741-line `explain_import.rs` human/JSON import analysis).
- **What happens today:** None of the 4 commands exist in `crates/k1-cli/src/lib.rs:106-182`. (`?goal` prints only the first error in human text; `check` prints a flat file-level `axioms:` list; `origin/claude/design-goals` adds in-proof tactics, not a `heather goals` CLI command.)
  - Searches: (1) `git grep -nE '"goals"|"obligations"|explain-import' -- crates/` → 0 hits; (2) `git grep -nE 'ImportExplanation|axiom_report|UnsolvedGoals' -- crates/` → 0 hits; (3) `crates/k1-cli/src/lib.rs:106-182` confirms only 12 commands.
- **Who used it:** Proof auditing (`axioms`), import hygiene (`explain-import`), interactive workflows (`goals`, `obligations`).
- **Why it matters:** No CLI tool can audit a theorem's transitive axiom chain or explain why an import is required.
- **How to get it back:** Rebuild `heather axioms` (small, over K1 `Const` graph) and `explain-import` (medium, over `k1-modules` read tracking).
- **How sure:** Certain.

### C-09 — `heather eval` replaced by narrower `heather run`
- **Class:** E (replaced by `heather run` per `docs/infrastructure/projects-and-packaging-design.md:260`: *"`run` covers part of `eval`"*)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/eval.rs` (539 lines) evaluated any closed Heather expression (`heather eval <file> <expr> [--type T] [--limit N] [--check]`) for arbitrary types (`Nat`, `Bool`, `Char`, `String`, nested `List`/`Option`, structs/ADTs via `shown.rs`) without needing a C compiler, and `--check` verified the result by kernel `refl`.
- **What happens today:** `crates/k1-cli/src/run.rs:11-88` only compiles named top-level functions through host `cc`/`gcc`, accepts only `Nat`, `Bool`, and `List<Nat>` (`AbiType::Value => None`), refuses `*` and most `decreases` (`build.rs:103-106`), and cannot evaluate ad-hoc expressions or run `--check`.
  - Searches: (1) `git grep -nE '"eval"|show_global|eval_read' -- crates/` → 0 hits; (2) `git grep -nE 'eval_value|eval_checked' -- crates/` → 0 hits; (3) direct read of `crates/k1-cli/src/run.rs:11-88`.
- **Who used it:** Quick expression checks, DFA table extraction (`examples/owned-native/matchers.hthr`), `scripts/float-conformance`.
- **Why it matters:** Evaluating a string/struct/arbitrary expression or a function using `*` or `decreases` is impossible from the CLI today.
- **How to get it back:** Rebuild `heather eval` over `k1-arena` + a value printer (M-10) (size: medium).
- **How sure:** Certain.

### C-10 — `heather env [--json]`, `-Z` switches, `--trace` channels, and 41 of 42 declared env vars missing
- **Class:** A (`-Z`, full `heather env [--json]`, remaining `HEATHER_*` vars) + E (`env` library path → 1 line of `heather --version` at `lib.rs:82-85`; `--trace` timing → `check --timings/--profile/--watch` via `crates/trace`)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/{env_cmd.rs,switches.rs}` + `args/spec.rs:2731-2800` exposed `heather env [--json]`, 5 `-Z` switches, 16 `--trace` channels, and 42 declared env vars (41 `HEATHER_*` + `NO_COLOR`).
- **What happens today:** `crates/k1-cli/src/library.rs:5,13` (`HEATHER_LIB_DIR`) is the **only** `HEATHER_*` env var read anywhere in `crates/` (0 in `k1-modules` and `trace`). `NO_COLOR`, `HEATHER_CACHE_DIR`, `HEATHER_LIMITS`, `HEATHER_KERNEL_WORKERS`, and `HEATHER_TIMINGS` are all unread.
  - Searches: (1) `git grep -nE '"env"|Z_SWITCHES|HEATHER_TRACE|HEATHER_CACHE_DIR|HEATHER_KERNEL_WORKERS' -- crates/` → 0 hits; (2) `git grep -nE '"--trace"|"-Z"' -- crates/` → 0 hits; (3) `git grep -nE 'env::var' -- crates/k1-cli/ crates/k1-modules/ crates/trace/` → only `HEATHER_LIB_DIR` in `k1-cli/src/library.rs:5,13`.
- **Who used it:** Debugging and CI scripts inspecting active environment and worker/cache settings.
- **Why it matters:** Users cannot configure cache paths, worker counts, or color via environment variables or inspect active settings as JSON.
- **How to get it back:** Read `NO_COLOR` and worker/cache env vars where needed (small); leave legacy-internal vars retired.
- **How sure:** Certain.

### C-11 — Resident `heather daemon` missing (Class A); `heather watch` degraded (Class C)
- **Class:** A (`daemon`; `projects-and-packaging-design.md:247,261` is not a drop decision) + C (`watch`)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/daemon.rs` (4,001 lines) kept prelude, scan cache, and worlds resident in RAM (`heather daemon [status|stop]`, `--daemon`/`--no-daemon`); `heather watch` ran in-process over `ResidentState`, supported `--interval-ms`, watched the exact imported closure of standalone files, and debounced 20 ms.
- **What happens today:** No `daemon` command. `crates/k1-cli/src/watch.rs:20-43` spawns a fresh `heather check` subprocess per save, hardcodes 200 ms polling (`line 41`), refuses standalone files outside a `heather.toml` project unless `--root` is given (`lines 21-25`), watches only `src/` + `heather.toml`, and prints raw `\x1b[2J\x1b[H` ignoring `TERM=dumb`/`NO_COLOR` (`line 37`).
  - Searches: (1) `git grep -nE '"daemon"|--socket|--idle-secs|--interval-ms' -- crates/` → 0 hits; (2) `git grep -nE 'ResidentState|UnixStream|HTHD' -- crates/` → 0 hits; (3) direct line-by-line read of `crates/k1-cli/src/watch.rs:1-43`.
- **Who used it:** Interactive edit-check loop (`heather watch`, `heather daemon`).
- **Why it matters:** `heather watch foo.hthr` fails outside a project without `--root`, and every edit pays subprocess startup.
- **How to get it back:** Allow standalone file paths + `--interval-ms` + `TERM=dumb`/`NO_COLOR` check in `watch.rs` (small); wire `Client::check` for resident watch/daemon (medium).
- **How sure:** Certain.

### C-12 — `heather check` flag gaps (`--no-cache` / `verify` Class B; multi-`-L` Class E; worker knobs Class C; `--only`/`--expectations`/`--unbuilt` Class A)
- **Class:** B (`heather verify` / uncached project check) + E (repeatable `-L` → single `--root` + auto library discovery) + C (hardcoded parallel width) + A (`--only`, `--expectations`, `--unbuilt`)
- **Area:** 7 (Commands)
- **What you could do before:** `heather check` accepted `--no-cache`, repeatable `-L <dir>`, `--only <decl,...>`, `--expectations` (`// expect-error`), `--kernel-workers`, `--build-jobs`, `--unbuilt`, plus `heather verify`.
- **What happens today:** `crates/k1-cli/src/check.rs:64-65` always enables `target/cache` inside a project with no `--no-cache` flag; `heather verify` is explicitly open (**Class B**, `docs/infrastructure/projects-and-packaging-design.md:257,285-291`: *"Wanted, in a stronger form... `heather verify`. Not built."*). Repeatable `-L` is replaced by a single `--root` (`args.rs:38` rejects duplicates) + auto library lookup (**Class E**). Worker count is hardcoded to `available_parallelism().clamp(2, 16)` in `crates/k1-modules/src/schedule.rs:14` (**Class C**). `--only`, `--expectations`, and `--unbuilt` are absent (**Class A**). (Note: `heather test` for `tests/` folder was explicitly dropped as **Class D** in `projects-and-packaging-design.md:258`.)
  - Searches: (1) `git grep -nE '--only|--no-cache|--expectations|--build-jobs|--unbuilt' -- crates/` → 0 in `k1-cli`; (2) `git grep -nE '--kernel-workers|"verify"' -- crates/k1-cli/` → 0 hits; (3) direct read of `check.rs:64-65`, `args.rs:38`, `schedule.rs:14`.
- **Who used it:** CI verification, negative `.hthr` tests (`--expectations`), single-decl isolation (`--only`).
- **Why it matters:** Inside a project you cannot force an uncached check without deleting `target/cache`, and you cannot cap worker threads from the CLI.
- **How to get it back:** Add `--no-cache`, `--jobs`, and `heather verify` (`wire` + `replay`) in `k1-cli` (size: small).
- **How sure:** Certain.

### C-13 — Project scaffolding & cache commands: settled simplifications (Class D) plus small CLI regressions (Class C)
- **Class:** D (templates, shared cache/`cache status`/`prune`, `heather-toolchain`/semver ranges, `[paths]`, `[policy]`) + C (`new --name`, `init [<dir>]`, `gc` scope)
- **Area:** 7 (Commands)
- **What you could do before:** `heather new <dir> [--name N] [--bin|--math|--lib|--dropin]`, `heather init [<dir>]`, `heather cache status|prune`, `heather-toolchain` with semver ranges.
- **What happens today:**
  - **Settled drops (Class D):** `docs/infrastructure/projects-and-packaging-design.md:248,255,265,269-284` (*"1 to 3 are decided: Minus agreed to them as built on 2026-12-23"*) drops shared cache + `cache status`/`prune` (Decision 1), `heather-toolchain` + semver ranges + `--ignore-toolchain` (Decision 2), and 4 starter templates (Decision 3).
  - **Small regressions (Class C):** `heather new` lost `--name <name>` (`lib.rs:110-113`, `new.rs:43-48`), `heather init` rejects optional `<dir>` (`lib.rs:114-117`), and `heather gc <cache-dir>` (`gc.rs:6-64`) prunes only orphaned `.k1r` sidecars (no `.k1s`/`.k1t` pruning or `--max-size`).
  - Searches: (1) `git grep -nE 'heather-toolchain|--ignore-toolchain|--max-age-days|--max-size' -- crates/` → 0 hits; (2) `git grep -nE '--name\b' -- crates/k1-cli/src/` → 0 hits; (3) direct read of `lib.rs:110-117` and `gc.rs:6-64`.
- **Who used it:** New project creation and cache maintenance.
- **Why it matters:** `heather new dir --name pkg` and `heather init sub/dir` are tiny ergonomic wins; `gc` leaving stale `.k1s` segments allows unbounded cache growth.
- **How to get it back:** Add `--name` to `new` and optional `<dir>` to `init` (size: small).
- **How sure:** Certain.

### C-14 — `heather fmt` default changed from in-place to stdout and fails on parse errors
- **Class:** C (changed default behavior; also gained `--write`, `--quiet`, and zero-arg project formatting)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/fmt.rs:54-69` formatted files in-place by default, printed `fmt: M of N file(s) reformatted`, formatted best-effort on partial/unparseable source, and exited `2` on I/O/usage errors.
- **What happens today:** `crates/k1-cli/src/lib.rs:146-150,195-210` prints formatted text to stdout by default (concatenated without separators if given a directory!), prints no reformatted count, returns `Err` on parse errors (`syntax-v2/src/fmt.rs:889-896`), and exits `1` on usage/I/O errors.
  - Searches: direct read of `crates/k1-cli/src/lib.rs:146-150,195-210` and `crates/syntax-v2/src/fmt.rs:889-896`.
- **Who used it:** Every contributor running `heather fmt`.
- **Why it matters:** Running `heather fmt src/` dumps concatenated files to stdout instead of formatting them or warning that `--write` is needed.
- **How to get it back:** Require `--write` or `--check` when given a directory (or multiple files), and print summary counts (size: small).
- **How sure:** Certain.

### C-15 — `heather x <task>` repository task runner missing
- **Class:** A (no drop decision; `projects-and-packaging-design.md:261` scopes it out of the projects doc; `.heather/config.toml` `[x]` was deleted later in `4f56c441b`)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/x.rs` ran named repo scripts (`test`, `issue`, `fmt`, `perf`, `linked`, `closures`) from any subdirectory via `heather x <task>`.
- **What happens today:** No `x` command in `crates/k1-cli/src/lib.rs:106-182`.
  - Searches: (1) `git grep -nE 'shell_line|unknown-task' -- crates/` → 0 hits; (2) full dispatch table in `crates/k1-cli/src/lib.rs:106-182`.
- **Who used it:** Repo contributors running scripts from subdirectories.
- **Why it matters:** Low priority if contributors invoke `scripts/*` directly; otherwise small to restore if `.heather/config.toml` returns.
- **How to get it back:** Leave or rebuild with C-02 (size: small).
- **How sure:** Certain.

### C-16 — `export k0` replaced by `wire`/`replay` (Class E); `dev sat` (Class E/A) and `dev probe` (Class A) missing
- **Class:** E (`export k0` → `heather wire` + `heather replay`; `dev sat` → Cargo example `crates/sat/examples/dimacs.rs`) + A (`dev probe`, `heather dev sat` CLI & exit codes 10/20)
- **Area:** 7 (Commands)
- **What you could do before:** `heather export k0` (`export_k0.rs`, 1,937 lines) exported `.k0`/`.k0b` certificates and `--emit-k0-5` ELFs; `heather dev sat` (`sat.rs`, 46 lines) ran DIMACS SAT solving with exit codes 10/20; `heather dev probe` (`probe.rs`, 2,532 lines) harvested tactic failures and ran proof-compression ladders. (`heather export web` / `web_bundle.rs` retired alongside `crates/web`.)
- **What happens today:** `heather wire` + `heather replay` replace `export k0` for K1 wire format (`lib.rs:124-128,162-180`), with no K0 `.k0`/`.k0b` CLI export. `crates/sat` is still in the workspace (with `crates/sat/examples/dimacs.rs`), but `heather dev sat` is gone. `dev probe` is completely absent.
  - Searches: (1) `git grep -nE '"sat"|"probe"|export-k0|web-bundle' -- crates/k1-cli/` → 0 hits; (2) `git grep -nE 'parse_dimacs' -- crates/` → only `crates/sat/{src/lib.rs,examples/dimacs.rs,src/tests.rs}`; (3) `git grep -nE 'k0_5|k0b|encode_bin' -- crates/k1-cli/` → 0 hits.
- **Who used it:** K0 verification scripts, SAT CLI users, tactic-automation research (`probe.rs`).
- **Why it matters:** `dev probe` was a major automated tactic-diagnosis tool; `dev sat` is a 46-line wrapper around a crate still in the workspace.
- **How to get it back:** Re-expose `sat` if wanted (small); rebuild `probe` for K1 tactics if needed (medium–large).
- **How sure:** Certain.

### C-17 — Object performance modeling (`obj perf` Class B) and `obj fit|sim|superopt|mine-rules` + `perf_heatmap.rs` (Class A) missing
- **Class:** B (`obj perf` processor model agreed to return: `docs/native/compiler-design.md:617-618`: *"**The earlier processor model comes back (agreed).** ... It returns as one such model as soon as part D gives it instructions to look at (§16)."*) + A (`obj fit`, `obj sim`, `obj superopt`, `obj mine-rules`, `perf_heatmap.rs` — ~12,400 lines with no drop decision)
- **Area:** 7 (Commands)
- **What you could do before:** Five `heather obj` subcommands (`perf_obj.rs` 2,258L, `perf_heatmap.rs` 2,806L, `perf_fit.rs` 869L, `perf_sim.rs` 4,874L, `perf_superopt.rs` 1,562L, `perf_mine_rules.rs` 2,362L) provided static x86-64 port/latency modeling, ANSI/HTML assembly heatmaps, empirical host CPU calibration, OoO/cache/branch simulation, `bv_decide` bitvector superoptimization, and corpus-wide optimizer rule mining.
- **What happens today:** None exist in `crates/k1-cli`.
  - Searches: (1) `git grep -nE 'perf-obj|perf-fit|sim-obj|superopt|mine-rules|heatmap' -- crates/` → 0 hits; (2) `git grep -nE 'CoreProfile|explain-optimizer' -- crates/` → 0 hits; (3) `crates/k1-cli/src/help.rs:10-154` confirms no `obj` commands.
- **Who used it:** Native compiler optimization and performance tuning (`docs/native/performance-models-design.md`).
- **Why it matters:** `obj perf` is already planned for Part D; `obj sim`, `superopt`, and `mine-rules` were substantial native-compiler tools lost without a recorded decision.
- **How to get it back:** Port `obj perf` alongside Part D (medium); port/rebuild `fit`/`sim`/`superopt`/`mine-rules` as native optimizer matures (large).
- **How sure:** Certain.

### C-18 — `build` and `run` currently C99-only for user functions; `--owned` hardcoded to 16 built-in kernels (Cross-ref Area 10)
- **Class:** B (new native compiler planned in `docs/native/compiler-design.md:1053` and `issues/c-backend-multiplication-and-memory.md:31`: *"[The native compiler] will replace this backend"*) + C (current `build`/`run` C99 stopgap)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/owned*.rs` compiled any user `owned fn` to certified x86-64 ELF/`.s` (`--emit`, `--stack`, `--arena`, `--arg`, `--symbol`, `--explain-optimizer`).
- **What happens today:** `crates/k1-cli/src/build.rs:88-112,272-298` compiles ordinary K1 functions via C99 (`--opt`, `--target`, multi-`--export`, `--header`, `--emit-c` are new), limited to `Nat`/`Bool`/`List<Nat>` and refusing `*` and most `decreases`. `build/owned.rs:6-16,95` is hardcoded to the 16 built-in `k1-owned` kernels (plus new `verify-cert`).
  - Searches: direct read of `crates/k1-cli/src/{build.rs,build/owned.rs,run.rs}` and `issues/c-backend-multiplication-and-memory.md:14-31`.
- **Who used it:** Native code users (see Area 10 for full breakdown).
- **Why it matters:** Users cannot compile their own functions to verified machine code from the CLI yet.
- **How to get it back:** Wire `lib/native/` into `heather build` once Part D object emission lands (size: large).
- **How sure:** Certain.

### C-19 — Cyclic file imports refused (Class B) and `docs/showcase/showcases.tsv` runner missing (Class A)
- **Class:** B (cyclic imports: `docs/infrastructure/projects-and-packaging-design.md:315,318-319`: *"Written for the previous toolchain, and still the plan... K1 also refuses files that import each other in a circle, so the first point about cycles would have to be built."*) + A (`showcase.rs` missing; `docs/showcase/showcases.tsv` orphaned and `scripts/showcase:85,95-96` broken)
- **Area:** 7 (Commands)
- **What you could do before:** `crates/cli/src/loader.rs` loaded cyclic import graphs via Tarjan SCCs; `crates/cli/src/showcase.rs` checked `docs/showcase/showcases.tsv`. (`world.rs` was already obsolete pre-cutover and `examples/relational_context.rs` was explicitly temporary.)
- **What happens today:** `crates/k1-modules/src/files.rs:314-327` refuses cyclic imports (`"import cycle: ..."`), and nothing in `crates/` reads `docs/showcase/showcases.tsv`.
  - Searches: (1) `git grep -n 'showcases\.tsv' -- crates/` → 0 hits; (2) direct read of `crates/k1-modules/src/files.rs:314-327` and `projects-and-packaging-design.md:315-319`.
- **Who used it:** Cyclic module layouts, showcase verification (`docs/showcase/`).
- **Why it matters:** Mutual recursion across files is rejected; 33 showcase `.hthr` files have no test runner.
- **How to get it back:** Port SCC loading into `k1-modules` if needed (medium); port or archive `docs/showcase/` (small).
- **How sure:** Certain.

---

## Verified Present / New in K1 CLI (`crates/k1-cli`)

- **12 clean subcommands** (`heather` and `heather-k1` share one binary): `new`, `init`, `check`, `watch`, `run`, `build`, `fmt`, `verify-cert`, `wire`, `replay`, `parse`, `gc`.
- **New K1 capabilities:** `heather parse`, `heather wire` + `heather replay [--arena] [--fuel] [--partial] [--json]`, `heather verify-cert [--json] [--oracle]`, `heather check --profile <file>` & `--watch <decl>` & stderr `--timings` critical-path summary, `heather build --opt/--target/--header/--emit-c` + multi-`--export`, `heather fmt --write/--quiet` + zero-arg project formatting, and automatic `std` library discovery via `HEATHER_LIB_DIR` / `../share/heather/lib` / checkout `lib`.
