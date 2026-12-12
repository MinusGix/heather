---
title: One declared CLI grammar, typed output events, and a visible verdict
status: open
labels: [tooling,cli,ai,design,diagnostics]
area: infrastructure
created: 2026-12-11
updated: 2026-12-12
---

The `heather` CLI grew one subcommand at a time: nineteen subcommands,
parsed by hand in separate loops and again by the daemon's fast path,
beside ~40 `scripts/*` and ~60 `HEATHER_*` variables, some of which change
what a run means without showing up in its output. Agents learn it from
`CLAUDE.md` rather than from the tool.

Design proposal (direction accepted 2026-12-11): `docs/infrastructure/cli-design.md`.
The five moves are: one declared grammar that the parser, help,
`help --json`, the daemon's decision and a docs lint all read; one typed
event stream rendered as human, short or JSONL, with readable `family/name` codes (`conv/mismatch`) and
`heather explain`; the ok line's content as a typed assurance record, with
anything that weakens a verdict required on the command line; a run record
per run (`heather show run:last`) so output is bounded and nothing is lost;
and an explicit environment (`.heather/config.toml` workspace defaults, `-Z`,
`--trace`, `heather env`), plus `heather x` as one front door for the
scripts.

Phases P0 to P5 are in the doc's §11. P0 (the spec engine, with flags
unchanged) and P1 (events, codes and `check --json`) come first.

## What it assumes from elsewhere

- **[[ai-facing-tooling]]** owns "every failure returns its search state as
  data". Assumed here only: the CLI's event schema is the serialization
  that issue's features emit into, shared with the LSP.
- **[[limits-flag]]** owns the rails as a flag. Assumed here only: a
  workspace default may set them; the supervisor in §8.2 closes its "Left"
  items.
- **[[lemma-selection-and-search]]** owns `heather search`. Assumed here
  only: its slot in the command tree and its output schema.
- **[[agent-skills-pack]]** describes the CLI. Assumed here only: skills are
  checked against `help --json` once that exists (§7.4).

## Log

- 2026-12-11: Decided by Minus: (1) diagnostic codes are readable dashed names (conv-mismatch), for intuition and grepping; (2) workspace configuration is .heather/config.toml, matching Cargo's .cargo/config.toml; (3) build/run go to owned fn; (4) a terminal never changes the format or content, only adds colour and prettier glyphs to the human rendering; (5) the supervisor process is accepted. Recorded in docs/infrastructure/cli-design.md §13.
- 2026-12-11: Revised: codes are `family/name` (conv/mismatch, tactic/omega-stuck), each part lowercase and dashed; Minus preferred the slash form after all.
- 2026-12-11: P1 landed: `crates/elab/src/codes.rs` (codes by variant and opening words, `elab/unclassified` otherwise), coded headings in every rendering, `crates/cli/src/report.rs` (one Reporter for the process and the daemon, `--format human|short|json`, the verdict record), `heather explain` with 22 pages in `docs/diagnostics/`, and codes in the LSP. Status and what is left: docs/infrastructure/cli-design.md §11.1.2.
- 2026-12-12: P2 landed: `.heather/config.toml` (crates/cli/src/config.rs; `[paths]`, `[defaults]`, `[profile.*]`, `[x]`; the checkout's file makes `--limits dev` the default here), `-P` profiles expanded at the front door, `-Z` and `--trace` over the old variables (crates/cli/src/switches.rs) with `-Z` named in each verdict, `heather env [--json]`, and help topics. Status and what is left (the daemon's `Effective` handshake, `trace` events): docs/infrastructure/cli-design.md §11.1.3.
- 2026-12-12: P3 (records and rails) landed; status and deviations in docs/infrastructure/cli-design.md §11.1.4. Run records under target/heather/runs/ (cmd.json, events.jsonl, end.json; [runs] keep, HEATHER_RUNS=off), numbered diagnostics with summary and module::decl, `heather show run:<ref>[#dN|#goals|#timings]` and `show runs`, `--max-output <size>` (also a [defaults]/profile key; the checkout's agent profile sets 16KiB), `check @failed` (expands to the refused targets; `--only` waits for a failed module's previous image). Stops: exit 3 with error[rail/cpu] / error[rail/memory], 4 with error[internal/panic], 130 at an interrupt, each naming the declaration begun last and finishing the record. No supervisor process: an in-process watcher on a self-pipe (SIGXCPU at a soft CPU limit 2 s under the hard one, SIGABRT under an address-space limit, SIGINT), because tests and the runner rely on the run's own pid. Left: the term budget and `--full`, `@failed` declarations, trace events, the stop's source position.
- 2026-12-12: P4's agent-facing half landed; status and the one deviation in docs/infrastructure/cli-design.md §11.1.5. Targets for `check` and `goals` (crates/cli/src/targets.rs): a module (`list`), a declaration (`list::List::len_append`, `file.hthr:<line>`, as `--only` plus its file, so with the cache), `@changed`, with `cli/unknown-target` (nearest names) and `cli/target-needs-cache`; `heather goals` (open goals with their context); `check -e '<src>'` / `check -` with `--import` (`<-e>`, `<stdin>`; `cli/source-conflict`); `heather help agents`; `--only` with no stored image is `check/only-no-image`. Left: noun-verb names, `build`/`run`/`fix`, `--plan`, `heather x`, targets for the other commands.
- 2026-12-12: The rest of P4 landed; status and deviations in docs/infrastructure/cli-design.md §11.1.6. The tree: `native {owned, x86, elf, reflect, warm, exports}`, `obj {lift, audit}`, `export {k0, web}`, `dev {probe, sat}`, each old name an alias that prints its new path on stderr (`spec::RENAMED`; `main` and the daemon still dispatch on the old names). `heather build file.hthr::f [--emit elf,asm,report] [-o out]` and `heather run file.hthr::f -- args` over `native owned`; `heather fix` with `--dry-run` and `--diff` (crates/cli/src/diff.rs); targets for `fix`, `watch`, `obligations`; `heather x [task]` over `[x]` (crates/cli/src/x.rs); `check --plan` (replay counts per policy, the last such run's wall and CPU time from its record, the CPU rail). New codes `cli/unknown-task`, `cli/flag-conflict`, `cli/bad-value`. Deferred: §6.6's move of human diagnostics to stdout (short and JSON already write only to stdout; the move only churns human fixtures). Left: `@failed` declarations, `__build-worker`, `show NAME`, P5.
- 2026-12-12: The showcase's critique, fixed; status in docs/infrastructure/cli-design.md §11.1.7. Only the targets' warnings are printed (imports' are recorded with `"import":true` and counted in `hidden_warnings`; `--all-warnings` prints them); under `--max-output` errors are released before warnings; `summary` and the short format are the message's first sentence, at most 200 characters; kernel rejections read `the kernel rejected `x` (NotConvertible): <why>`, with each `TypeError` in words when no note explains it (`codes::kernel_phrase`); new code `elab/arity`, and `cannot infer`/unbound phrasings classified; a declaration target on a module with no stored image checks it whole instead of `check/only-no-image`; stale-image notices are one line (`show run:last#cache` lists them); `@failed` skips `-e`/stdin runs; short warnings carry ids; `check -h` drops `--dry-run`/`--diff`/`--plan`; records keep the `typed` line; `help --json <command>`; a closed stdout exits 141, not `internal/panic`; the event stream's schema is `docs/infrastructure/check-events.schema.json`, held to real runs by `crates/cli/tests/events.rs`. Left: a declaration target's verdict says nothing of the target itself when another declaration of its module fails.
- 2026-12-12: A declaration target's verdict names the target's own status (docs/infrastructure/cli-design.md §11.1.8): `check_module_delta_only` keeps the forced names it met on a refusal (`OnlyRefused`), the session judges each named declaration `ok`/`failed`/`not-checked`/`not-found` from where the module's errors are, the short line appends ``; `m::f` itself checked; the module's errors are in other declarations`` (human: on stderr), and the JSON verdict carries `decls`. The module's verdict and exit code are unchanged.
