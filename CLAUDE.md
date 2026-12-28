# Heather — working notes for agents

For K1 builds and library checks follow [README.md](README.md),
[AGENTS.md](AGENTS.md) and the [CLI guide](crates/k1-cli/README.md).
`heather --help` lists the commands. The notes for the previous toolchain
(its crates, images, `--limits`, run records and linked modules) are in
`git show legacy-final-2026-12:CLAUDE.md`.

## How to read this file

- **Hard rails (§1) are non-negotiable** — they prevent machine-wide OOMs,
  corrupted builds, or massive git churn.
- **Everything else (§2–§4) is working defaults and context, not dogma.** Use
  engineering judgment. If a default doesn't fit the problem you're actually
  solving, adapt it and explain why.
- **Optimize for the real goal, not a literalist reading of a prompt or
  checklist.** If you hit an obvious bug, spec gap, or awkward design flaw
  while implementing, fix it directly (with a test if appropriate) and track
  what you changed, rather than building a fragile workaround to stay strictly
  inside an initial plan.
- **Aim for beauty in every layer, not just passing checks.** Lean into the
  intuition that *"this can be better."* Read exported APIs the way a user
  opening the module for the first time would—doubt old comments and local
  habits instead of copying them, fold new language features back down into
  lower layers rather than bolting wrappers onto the side, and fix clear
  improvements or raise larger design questions openly.
- **Performance issues are never a license for permanent inelegance.** Don't
  hide APIs behind opaque hacks, special-case fallback tactics, or degraded
  syntax because the clean path is slow today. Measure (`scripts/perf why`),
  fix the real bottleneck, or file the root issue so the engine improves.
- **Give subagents room to breathe.** Communicate the real goal, taste, and
  hard rails without over-constraining every move; invite them to notice
  awkwardness, raise uncertainties, and propose cleaner designs while you
  review carefully.
- **Keep the outcome in view.** When picking work, read `scripts/issue queue`
  and `scripts/issue resume <id>`. Before pursuing another special case, try
  the real caller and look for a shared solution. Record what works and what
  remains in the [handoff](work/README.md). Minus sets the order.
- **Be willing to file issues (`scripts/issue`).** When you hit a language
  wart, missing tactic capability, confusing diagnostic, or perf trap that
  forces a workaround, file (or update) an issue so it gets fixed at the root
  instead of calcifying into folklore. See `docs/agent-policy.md` for what
  to fix yourself, what to ask, and how to mark a workaround.
- **Writing Heather proofs or library code?** Read **`docs/proof-guide.md`**
  first (concise map of tactics and surface syntax) so you don't hand-roll
  boilerplate the language already automates.

---

## 1. Hard rails

These exist because violating them breaks the machine or the repo:

- **Run Rust tests only via `scripts/test`**, never bare `cargo test`.
  `scripts/test` wraps `cargo test` in `ulimit -v/-t` and a thread cap; a
  runaway test or unbounded term check can OOM the whole machine.
- **Cap every direct `heather` run with `scripts/capped`**: a runaway check
  can take all of the machine's memory. `scripts/capped target/release/heather
  check ...` applies 8 GiB of address space, 120 CPU-s and no core file.
  Loosen it deliberately per run (`MEMORY_GIB=16 CPU_SECONDS=600
  scripts/capped ...`), never run uncapped. The K1 CLI has no `--limits`
  option, and nothing else applies a limit. Keep the wrapper out of user-facing docs.
  Other binaries (like `cargo run`) need the same cap.
- **Build before applying a cap**: `.cargo/config.toml` links with `mold`,
  which reserves ~8 GiB virtual address space per link. Under a cap, linking
  fails with `mold: cannot reserve … bytes of virtual memory`.
- **Never run `cargo fmt`** (at any scope): the Rust code is intentionally not
  rustfmt-formatted (`issues/fmt-not-enforced-decision.md`). Match surrounding
  style by hand. Do not change what `heather fmt` writes and run it over `lib/`
  without agreeing on a moment with Minus: `lib/` passes `fmt --check` today, and
  a pass touches nearly every file that other branches are editing.
- **Never share `CARGO_TARGET_DIR` across worktrees**: Cargo's mtime checks
  will clobber/rebuild the other worktree. Give each checkout its own
  `--cache` directory too (`target/k1-cache` is the one `scripts/test` uses).

---

## 2. Testing and iteration defaults

Pick the lane that matches the blast radius of your change, and adjust upward
if you suspect wider fallout:

| Change kind | Typical verification |
|---|---|
| Docs-only or issue-only | No suite (`scripts/issue check` for tracker edits). For a document that `docs/README.md` says to read first, `scripts/test -p heather-k1-cli --test front_door links` finds dead links |
| README, Getting Started, `examples/first-steps`, CLI help | `scripts/test -p heather-k1-cli --test front_door --test diagnostics` |
| Inner loop while editing Rust | `scripts/test -p <pkg> --test <name>` |
| Inner loop while editing `lib/` | `scripts/capped target/release/heather check --root lib --cache target/k1-cache <file>` |
| Final check for a round | Plain `scripts/test`, in the background |

**Whose failure is it?** For every failing test, say whether your change
causes it or master has it too, and how you know: run that one test on
unmodified master, or name the record. "It already failed" is something to
report, with an issue, and never a reason to stay silent. Say too when a run
was partial or incomplete. Below its result, `scripts/test` shows the last full
check of `master` and says of each test that failed whether it fails there too,
and since which commit.

**Tests should be fast.** A slow test that is worth having stays, but its
slowness says that the language, a tactic or the library isn't good enough
yet. Find the cause (`scripts/perf why`) and file it. Don't shrink the test
to hide it, and don't add a mode that skips it.

Useful mechanics:
- **One full lane**: plain `scripts/test` runs everything. With arguments it
  passes them to `cargo test` and the run is focused.
  `scripts/test --isolate PACKAGE TARGET TEST` runs one integration test, and
  `scripts/test --checks` only what comes before the tests: the scripts' own
  tests, the release build, the format, the check of `lib/` and clippy.
  `scripts/test --lints` runs clippy alone, the same way as GitHub.
  A full run starts several test binaries at once, as far as free memory
  allows. `HEATHER_TEST_JOBS=2` leaves more of the machine to other work.
- **Reading suite output**: check the exit status and the `== suite: N passed, … ==`
  line. `INCOMPLETE` or a missing summary means the suite did not finish. If a
  step before the tests failed, `== stopped at: … ==` names it.
  A full run also prints one `[done n/m] <target>: PASS|FAIL|INCOMPLETE` line
  per binary, with its time, CPU time and peak memory.
- **The check of `master`**: `scripts/sentinel` runs the full suite on a commit
  of `master` in a checkout of its own, and finds the commit that broke a test.
  `scripts/master-status` fetches its published record and shows it. If the
  record is too old for a failure you see, run that test on unmodified `master`
  yourself and append a row to `docs/infrastructure/master-failures.json` with
  the full SHA, the UTC date, the count and what you ran. It is shown until the
  next full check. [How Heather is tested](docs/infrastructure/testing-architecture-design.md)
  has the details.
- **The module cache**: `--cache` reuses a module when its source and the
  interfaces it read are unchanged. Each version of the checker has a folder of
  its own there. Its name comes from the checker's sources, so nobody changes a
  key by hand, and old results never hide a change
  (`crates/k1-modules/README.md`).
- **Unfinished proofs**: `?goal` prints the goal and the hypotheses in scope.
  Errors print as `path:line:column` with the source line.
- **Cloud prebuild**: `scripts/session-start` may be prebuilding in the
  background (`target/session-prebuild.log`), so a first `scripts/test` waiting
  on Cargo's lock is normal (`HEATHER_NO_PREBUILD=1` disables it).

---

## 3. Where to look before designing or proving

| Working on… | Start here |
|---|---|
| **Writing Heather proofs** | `book/src/getting-started.md`, `docs/proof-guide.md`, `docs/library/program-and-proof-style.md` (style) |
| **Choosing work / priorities** | `scripts/issue queue`, `work/README.md`, `docs/roadmap.md`, `scripts/issue areas`, `docs/agent-policy.md` |
| **Native code** | `docs/native/compiler-design.md` (the design and order of work), `docs/compilation-vision.md` (principles), `crates/k1-cli/README.md` (what `heather build` does today) |
| **Elaborator schemas / lowerings / generated terms** | `docs/testing-generated-terms.md` (vary literal vs. neutral scrutinee, open type, checking position, negative control) |
| **Type theory & kernel** | `docs/kernel/k1-spec.md` (the rules), `docs/kernel/k1-metatheory.md`, `docs/trust-base.md`. K1 has no layers or boxes. `docs/delam/` and `docs/kernel/type-theory-ledger.md` describe the kernel before it |
| **Repo doc map** | `docs/README.md` |

---

## 4. Repository conventions

These reflect why the codebase is shaped the way it is; follow them unless a
specific situation gives a clear reason not to:

- **Prefer Heather theorems over Rust tests when Heather can state the claim**
  (`docs/test-value-audit.md` §5). Client lemmas live in their module. State
  false mathematical claims as `¬` theorems. Refusal tests in Rust should
  assert the reason, not a bare `is_err()`.
- **Library names**: modules may share a name, and using an ambiguous one is
  an error at the use. See the Names section of `crates/k1-modules/README.md`.
- **Performance measurement**: don't spend time benchmarking ordinary feature
  or refactor rounds unless you added an inference route on a hot path or the
  task is specifically about performance. When you *do* measure, use
  `scripts/perf` (`perf/README.md`): it times cold, warm and edited checks and
  the slopes of each construct, and writes `target/perf/index.html`.
  `scripts/perf ab master` judges a change. `scripts/perf why NAME` shows what
  one declaration spends its time on. A construct that costs more than it
  should gets a program in `crates/k1-bench/src/lib.rs`. In docs, describe
  costs by shape/scaling rather than fragile wall-clock numbers.
- **Issue tracker (`issues/*.md`)**: managed via `scripts/issue`
  (`issues/README.md`). Issue files are the single source of truth; don't
  commit an `INDEX.md`.
- **Docs hygiene**: place new design docs in their area folder (`docs/README.md`),
  extend existing docs rather than multiplying them, delete or archive
  (`docs/archive/`) docs in the same change when their code is removed.
- **`owned fn` and `runtime fn` do not exist in K1.** Ordinary functions are
  compiled. `heather build` uses the compiler in `lib/native`, which proves
  x86-64 bytes for functions on words and buffers
  (`docs/native/compiler-design.md`). It is the only compiler: no C is made, and a function on `Nat` is refused.
  Whether `owned` comes back, as a check on ordinary functions, is being designed. `runtime fn` doesn't.
- **Commits**: keep verified changes in narrowly scoped, descriptive commits
  so work is easy to review and resume.
