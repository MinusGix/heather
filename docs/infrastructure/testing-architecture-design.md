# Testing architecture: what to make cheaper, and what to stop running

Status: design 2026-10-23. Minus's decisions the same day (§5): the
sentinel, a PR lane over stale images, and seeding fresh boxes. Those three
and single-flight image builds (§3.1.1) are implemented. Owner: `issues/testing-architecture.md`, which also holds the
measurements this note reads (box, commit, seconds). This note states costs
as shapes and ratios.

Minus's ask (2026-10-23): the suite is slower than he would like, fresh box
or not, and chipping at it target by target is not enough. Two directions:

- **Dramatic efficiency changes to the code itself**, including ones held
  back until Heather-in-Heather can vouch for an esoteric change to the core.
- **Smarter testing**: quick, about the relevant area, with a fuller run that
  raises an alert when several merged PRs interact badly.

This note reads where the time goes now (§1), then answers each direction
(§2, §3), and ends with an order of work and the decisions that are Minus's
(§4).

## 1. Where the time goes (2026-10-23, after #109, #130, #145)

Three runs of the plain full lane on one 4-CPU cloud box, each with
`HEATHER_SUITE_DECLS=1` so every test thread's declaration rows were kept.
The issue has the table; the shapes:

| run | what is cold | wall, relative to warm | test CPU, relative to warm |
|---|---|---|---|
| fresh container | `target/`, image store, verdict store | ~4x (compile is ~30% of it) | ~2.6x |
| after an elab edit (a comment is enough) | every semantic image (`Exact`) | ~1.6x | ~1.5x |
| warm, nothing changed | nothing | 1 | 1 |

Attribution, from the declaration rows (item seconds summed over every test
thread):

- **Warm, the suite is the tests' own work.** About four fifths of item time
  is the tests' own modules: generated certificates, mutants, probes. Half
  of it is kernel gate. The library prefix is replayed. What library work
  is left is by design (`support::library` elaborates `nat`/`list` from
  source once per process; certgen's `ir_v1` prefix per test), and it is a
  small share.
- **On a fresh box, almost half the item time is library modules elaborated
  more than once.** Every lib module that some test needs gets elaborated,
  which is the floor. On top of that, about twice the floor again goes to
  *the same module elaborated by several processes at once*: the three
  `lib_std_float_*` targets each build `round`/`ordered_field`, the three
  `tactic_*` targets each build `tactic`, both `function_ir_lower_*` targets
  build `x86_64_stack_runs`. They start together, all miss the empty image
  store, and none waits for another. `scripts/test` already works around
  this by hand for three prefixes (`semantic_x86_warmup`,
  `semantic_omega_warmup`, and `semantic_parser_warmup`, which builds the
  parser/showcase prefix one slice per process); nothing covers the rest. The kernel gate also
  runs on everything, because the verdict store starts empty.
- **After an elab edit (the usual PR),** every image is stale under `Exact`,
  so every library module is re-elaborated once (the floor, with the kernel
  vouched by the warm verdict store). The repeats left are the by-design
  ones and the same module built under different prefixes. The concurrent
  race barely shows here: with the kernel vouched, builds are short and the
  targets drift apart before they collide.
- **The test phase is throughput-bound**, as #109 found: summed target CPU
  over the job count is about the wall. A single long test such as
  `bv_omega_suite`, which runs some twenty cases serially in one `#[test]`,
  moves the tail and not much else. Cutting total work is what helps.

What a PR touches decides which of these runs it pays. Over the last fifty
merges, about half touched `crates/elab/src` or `crates/kernel/src`, about a
fifth were `lib/` and tests only, and about a fifth were docs or issues only.

## 2. Smarter testing

Today there are two lanes, `--fast` and full, and nothing ever runs on
`master` itself. Every round's final check is a full run of its own branch.
If two PRs interact badly after both merged, the next thread that fetches
master is the one that finds out. That is the gap Minus named, and it is the
cheapest one to close.

### 2.1 A post-merge sentinel (implemented: `scripts/sentinel`)

A scheduled cloud session runs the full lane on a **fresh** container at
`master`'s head, nightly or after every few merges. If master is red, it
bisects across the PRs merged since the last green run, files an issue
naming the PR (or the pair of PRs) that broke it, and posts in the project
chat. If master is green, it records the timing table so the suite's growth
shows up in the history.

Why a fresh container on purpose: it is the one configuration nobody tests
locally, and it is where cold-only failures live. `linux_wp` at the CPU rail
on a cold image store is one. [[linux-wp-cold-rail]] closed it with #133,
and it is failing cold again (another thread has it as of this note), which
is the kind of regression a daily fresh-box run would have flagged. Each run's data would also have answered
this note's §1 without a hand measurement.

This needs no repository change, only a scheduled task in this project's
environment. It is Minus's call because it spends container time daily and
writes issues on its own. GitHub Actions is the alternative. Its runners
for a private repository are 2-core, and the free minutes would cover
roughly one full run a day, so the cloud session is the better host.

### 2.2 Affected-target selection for a PR

`scripts/test --affected [BASE]`: the targets whose inputs changed since
`BASE`, plus a fixed smoke set, instead of all of them. What decides
"inputs" differs by what changed.

- **`lib/` changes.** The per-test module rows already say which library
  modules each target's process used, transitively, because module lists
  are dependency-first. Recording that set for every run (cheaply, without
  the full declaration rows) gives an exact module → targets map. Measured
  against the fifty-merge history, it is **less selective than hoped**:
  `nat`, `list` and `bool` sit under most of the suite, and half the lib-only
  PRs touched one of them. A lib-only PR would run from about a fifth to
  about four fifths of the suite's CPU, depending on which modules it
  touched. That is worth having, but not a different regime.
- **Rust changes.** Cargo's dep-info files say which test binaries a
  source file reaches. For `crates/elab/src` and `crates/kernel/src` that is
  every binary, so file-level selection is useless for half the PRs.
  Selecting finer than that needs a *coverage map*: build once with
  `-C instrument-coverage`, run each target, and record which functions it
  executes. Then a diff's changed functions select the targets that run
  them. This is ordinary test-impact analysis, and its miss mode is known:
  a change to data or a constant that no changed function reads. The
  sentinel (§2.1) is what catches those misses. The map is rebuilt by the
  sentinel run, so it never goes far out of date.
- **Docs and issues only.** Already "no suite" by CLAUDE.md.

A cheaper middle step that needs no coverage: **memoize target results.**
A target whose test binary is byte-identical, and whose recorded runtime
inputs (images, the few lib files read at runtime) are unchanged since its
last pass, is not re-run. A lib-only PR relinks only the binaries that
`include_str!` a changed file, so the rest of the suite is skipped soundly.
An elab edit relinks everything, so it gains nothing there. Family binaries
share one binary across their member files, so a family is re-run whole.

#### 2.2.1 Built (2026-10-30): selection in `--pr`

Unfiltered, `scripts/test --pr` runs only the test files its diff from the
merge base with `origin/master` can affect (`scripts/affected-targets.mjs`,
called after the build; `HEATHER_PR_AFFECTED=all` runs every one). It is
the fast lane's kind of optimisation (§5): unproven, with the sentinel's
nightly full run as the reference that catches a miss.

- **Compile-time inputs are Cargo's own.** Every unit's dep-info (`.d`)
  names its sources and every `include_str!` target, so an elab test that
  embeds a library prefix is selected by exactly the modules it embeds. A
  test's inputs are its own `.d`, the libraries of every workspace package
  it reaches (normal, dev and build edges from its own package, normal and
  build edges beyond), each build script's `rerun-if-changed` paths, and its
  own package's binaries (which an integration test may run). A dependency's
  binary is not an input: `crates/cli/src/native/` reaches the CLI's tests,
  not the elab tests that link only `heather_cli`'s library.
- **Family members are selected one by one.** A family binary's `.d` is the
  union of its members', so the selector splits it by the crate-root
  modules the family file mounts: each owns its file, its `mod x;` children
  and their literal includes, and a member's inputs are its own module's,
  those of each root module it names (`crate::name`, `support::name`), and
  whatever no module owns (support/mod.rs, a non-literal include), which
  counts for every member. The runner takes the member list
  (`--members`) and runs only those shards.
- **Run-time readers are found by their sources.** A test file whose own
  sources read files or spawn processes (`read_to_string`, `read_dir`,
  `Command::new`, `CARGO_BIN_EXE_`, or the CLI's loader, world, showcase or
  fmt entry points) may read anything under `lib/`, `examples/`,
  `docs/showcase/` or the editor corpus, so any change there selects it.
  These are the CLI's tests (the library gate, the showcase, the native
  gates), the syntax corpus walks, the cache's store tests, and a handful
  of elab files; about thirty of the suite's test files.
- **Everything else falls back.** A file no `.d` names under a crate selects
  that crate's tests, its dependents' and every run-time reader (a fixture
  under `tests/` only the crate's own and the readers; bench data only the
  crate's readers). Paths no test reads select nothing (`docs/` but
  `docs/showcase/`, `issues/`, `perf/`, `scripts/` but the harness, any
  `.md` no `.d` names). Anything else (a workspace manifest or lockfile,
  the harness itself, a path outside the known directories, no merge base)
  runs everything.
- **Warm-ups and doc tests follow.** A warm-up runs when its own target is
  selected (its prefix or the compiler changed, the only case in which its
  images need building; the library gate for the CLI store); doc tests run
  for the packages with a selected test. Nothing selected prints a zero
  suite line. The native-gate rule of #260 still applies on top.

Replayed over the last sixty merges, the shape is the one this section
predicted. An edit to `crates/{kernel,syntax,elab}/src` still runs nearly
everything, since every test links them; that is the coverage map's job,
not this one's. Native rounds (`crates/cli/src/native/`, `lib/native/`,
`lib/_tests/`) drop to the run-time readers plus their own files, about an
eighth of the test files; a lib-only change runs the readers plus the elab
files embedding the module, from about an eighth for a leaf module to about
half for `int` or `list`; docs-only and survey PRs run nothing. Weighed by
CPU the gain is smaller than by count, because the readers include the
suite's heaviest files (the showcase, the library gate); narrowing a reader
to the modules it actually loads (an import closure for the showcase, say)
is the next step if the profile says those dominate.

### 2.3 What the lanes would mean

| lane | when | what runs |
|---|---|---|
| inner loop | while iterating | `--only`, one `--test`, `--fast` (as today) |
| PR | a round's final check | `--affected` + smoke, `Exact` images |
| sentinel | nightly / after merges, fresh box | everything, then bisect if red |

The policy change is CLAUDE.md's "a round's final verification is a plain
`scripts/test`". It would become "`--affected`", with the sentinel holding
the full gate. Minus decides that, and only after the sentinel has run for a
while, so its alerts show how often `--affected` would have missed.

## 3. Dramatic efficiency changes

Ordered by what they would need to be trusted, because that is the real
dividing line. Heather-in-Heather is needed only for changes to what the
**kernel** accepts or to how it decides. Everything above the kernel is
untrusted by construction: the elaborator, caches of its *search*, the
test harness. It can be as clever as we like, because the kernel rechecks
what it produces. That covers more of the suite's time than it sounds:
about half of item time is outside the kernel gate.

### 3.1 No trust question at all (can start now)

1. **Single-flight image builds.** The fresh-box finding. A per-key
   advisory lock in the image store (`std::fs::File::lock`, stable): the
   first process to miss a key builds and publishes it, and a second
   process that misses the same key blocks on the lock, then replays. This
   removes the concurrent repeats, which are about twice the floor on a
   fresh box (it does not move the post-edit run, where the race barely
   happens). **Implemented with this note**: on a cold store the full lane's
   test phase fell by about a third (the issue has the numbers). A process
   blocked on the lock spends no CPU, so the waiter's rail is safe. The two hand-written
   warm-ups stay, though, for their other reason: the first process to
   take a lock still pays the prefix *and* its own suffix under one rail.
   It is the cheapest, clearest win in this note.
2. **Seed a fresh box's image store from master.** The sentinel publishes
   `target/semantic-test-images` for the commit it tested, and a fresh
   session fetches it (in `scripts/session-start`, beside the prebuild).
   Images are kernel-rechecked on replay, so a downloaded image can at
   worst be a miss. This is not true of the *verdict* store, which skips
   the kernel. Seeding that would be rung-1 trust in a network artifact,
   so it is not proposed. Compile caching for fresh boxes (`sccache` over a
   remote bucket) is the same idea for rustc, and it needs a storage secret
   in the environment.
3. **Relocatable images / declaration-slice replay**
   ([[relocatable-semantic-module-images]], [[declaration-slice-replay]]),
   already designed. They make an image independent of the prefix it was
   built under, so a module is elaborated once per build, not once per
   distinct test module list. The prefix duplication measured here is
   modest (images on disk outnumber distinct modules by about a third), so
   this matters mainly for edit invalidation (`nat` edited invalidates
   everything after it). It is not the first lever. The edit-invalidation
   half has since landed as the early cutoff
   (`docs/infrastructure/module-interface-cutoff-design.md`): in the stale lanes, an
   unchanged module's image is moved across an upstream edit it did not
   observe, and the sentinel audits those moves against elaboration.
4. **Caching the elaborator's search across runs.** Omega/CutSat results,
   instance resolutions, and tactic scripts' successful paths, keyed by
   their canonical goal ([[persistent-certified-fact-cache]]). A hit is
   reconstructed and kernel-checked as usual, so a stale or wrong entry is
   a miss, never a false theorem. The tests' own work, which dominates a
   warm run, is largely elaboration of generated content, and much of it
   repeats goals from run to run.
5. **Compiler optimisation of the hot libraries.** PGO (and BOLT) on
   `heather-kernel-lib`/`heather-elab-lib`, trained on the suite. The source
   does not change, so trust does not either. Interpreter-shaped code is
   PGO's best case. It would be measured on Minus's machine with
   `scripts/perf ab`, not on a cloud box.
6. **Parallel elaboration of proof bodies** (Lean's trick, proofs opaque;
   [[parallel-checking-and-caching]]). This helps a single check's wall,
   not the suite, which is throughput-bound. It belongs on the editor and
   agent loop's list, not this one.

### 3.2 Trust-neutral, but a project in its own right

7. **Proof by reflection instead of generated certificates.** The heaviest
   warm targets (`function_ir_*`, `linux_wp*`, the native gates,
   `lib_std_float_arith`'s closed evaluation) check **large generated proof
   terms per program**. A checker written in Heather and proved once, and
   then *run* by the kernel on each program, replaces thousands of
   generated theorems with one evaluation. It uses only the existing kernel
   rules, so there is no new trust. It is also exactly Minus's 2026-10-21
   direction for native: a compiler proved once, not per-program proofs.
   That makes the native rebuild the single largest test-cost lever, as a
   side effect. The catch is that it turns proof-checking cost into
   **kernel evaluation cost**, which is what §3.3 is about.
8. **Certificate replay (rung 2 of [[parallel-checking-and-caching]]).**
   Cache the kernel's conversion *decisions* and replay them. The kernel
   still judges every step, so no new trust, but it changes the kernel's
   interface and so wants a careful round. The fresh-vs-replay divergence
   oracle comes free with it.

### 3.3 Needs Heather-in-Heather first

These change the trusted base. The standing position
([[perf-tracking-consistent-environment]] log, 2026-08-18) is that they land
once Heather can prove the property that makes them safe, and first in the
development fast mode.

9. **A compiled evaluator in the kernel.** A bytecode machine in the style
   of Coq's `vm_compute`, or native code (`native_compute`), for closed
   evaluation. With reflection (7) it is the dramatic combination: proofs
   become evaluations, and evaluations become compiled code. The trust
   argument writes itself from this project's own line. The native
   compiler, *proved correct in Heather*, is the evaluator, and its
   correctness theorem is the adequacy argument
   [[kernel-acceleration-policy]] asks representation changes for. That is
   the payoff that ties Heather-in-Heather, the native line and test speed
   together.
10. **Trusting cached verdicts and images in the final gate** (rung 3, a
    certified cache). Once the producer of an image or a verdict carries a
    proof about itself, the full lane may skip rechecking replayed images
    (a visible share of warm CPU) and verdicts on a fresh box.
11. **Arena / hash-consed kernel terms**
    ([[kernel-arena-terms-frozen-prefix]]). Already decided as "rewrite
    later, behind a named trigger", with an adequacy paragraph drafted.
    Nothing here moves that trigger.

## 4. Proposed order, and Minus's decisions

Cheap and clearly good, to implement once agreed:

1. **Single-flight image builds** (3.1.1). Done in the same PR as this
   note, measured on a cold store.
2. **The sentinel** (2.1). It needs Minus's yes on a recurring scheduled
   task, its cadence (nightly, or after N merges) and where it reports.
3. **Record each target's module set on every run** (the input to 2.2's
   `lib/` map and to the result memo). Then `--affected` for lib-only and
   test-only PRs, and the result memo.

Decisions that are Minus's:

- Whether the PR lane becomes `--affected` + smoke with the sentinel as the
  full gate (2.3), and when, given the sentinel's data.
- Whether to build the coverage map for Rust-edit selection (2.2). It is a
  real tool to maintain, and it is the only selection that helps half the
  PRs.
- Where the reflection direction (3.2.7) sits relative to the native
  rebuild that already wants it. This note argues they are the same work.
- Whether seeding fresh boxes from master (3.1.2) is worth a storage
  location for images (and later `sccache`).

## 5. Decided (Minus, 2026-10-23), and how it was built

Minus took the sentinel, a PR lane over stale images, and seeding fresh
boxes, and framed what is behind all of it: modules should be trusted and
shipped, and the arcane optimisations that would make invalidation fine
grained want Heather-in-Heather's proofs. The bridge until then is **two
tiers of trust**. A fast lane may use an optimisation nobody has proved; the
nightly sentinel runs the plain reference path and compares, so a divergence
names the optimisation that lied. Heather-in-Heather later promotes an
optimisation from "checked nightly" to "proven".

- **`scripts/test --fast`** is the local edit loop. Unfiltered, the runner
  selects native integration tests and K0/export sweeps by source path.
  New `crates/cli/tests/native*.rs` and `crates/{core-kernel,export}/tests/*_sweep.rs`
  tests enter the acceptance suite automatically. Fast keeps three checks of
  native support discovery and refusal, two small K0 replays and a list
  export. It also keeps library structure checks, benchmark inventory and
  kernel differential tests. It omits the library acceptance and bundled
  native library checks, native certificate builds and optimizer explanation,
  and the benchmark fixture round. The runner reports how many binaries were
  omitted or restricted. The workspace build still compiles those targets.
  To run an acceptance target with cross-build imports, name it directly, e.g.
  `scripts/test --fast -p heather-cli --test native_owned`. Both forms retain
  the global skips for `the_full_ir_library_checks` and `slow_acceptance_*`.
  Use the plain suite for exact imports and all acceptance checks.
- **`scripts/test --pr`** is a round's final check: every test, with
  semantic images other builds wrote replayed (kernel-rechecked, or vouched
  for by the verdict store), so an elab edit no longer re-elaborates every
  library module. Plain `scripts/test` keeps the exact policy; a round runs
  it only when it changes the image format, the caches or the loader.
  Since 2026-10-29 the native certificate gates run in it only when the diff
  touches what they check, plus one smoke tool; the sentinel runs them
  nightly (issues/pr-lane-cost-2026-10-29.md).
  Since 2026-10-30 it runs only the test files the diff can affect (§2.2.1).
- **`scripts/sentinel run`**, nightly from a scheduled cloud session on a
  fresh container at `master`: the exact-policy suite. Green, it publishes
  the image stores to the orphan branch `claude/sentinel-images` and reports
  targets whose CPU grew past the last green run's, and how many library
  images the current compiler elaborated differently from the last green
  run's (the stale lane's blind spot, made visible). After a complete red
  suite it bisects each failing target over the first-parent merges since
  the last green run. An incomplete suite skips the bisect. An incomplete
  probe leaves its target's first failing merge unknown.
- **Sentinel evidence.** A clean checkout at the remote master tip publishes
  `latest.json` to `claude/sentinel-status` before starting the suite and
  before the potentially long bisect or audit. The local copies live in
  `target/sentinel/{latest.json,report.md}`. A `running` record with no
  completion means the result is still unknown. Even a hard stop leaves the
  commit, time and last phase. The previous failure stays visible while the
  next run is pending. A failed audit or publication can leave a passed suite
  and an incomplete sentinel run. Check both the suite line and the reason.
  The November 16 run lost its report when the session expired during
  bisection (`issues/master-red-2026-11-16.md`). Checkpoints preserve the
  measured result even when that happens.
- **Local diagnosis.** `scripts/sentinel run --local` runs the exact suite
  with the checkout's existing caches and disables seed downloads. It leaves
  `local.json` beside the report and preserves the last master record.
  It never publishes or bisects.
  Both modes exit 0 for success, 1 for a completed red run or 2 for an
  incomplete run. `scripts/master-status` shows the recorded master results.
- **Seeding**: on a fresh cloud box `scripts/test` first unpacks the
  sentinel's stores (`scripts/sentinel seed`). Images only: a seeded image
  is rechecked on replay, a seeded verdict would not be. (The CLI stores
  keep their verdict file inside the store directory, so the seed has
  carried those two files since it began: an open decision in
  `issues/sentinel-seed-follows-master.md`.)
- **The seed is the images the run used**, not the stores: a store keeps
  every image of earlier trees until its budget is spent, and the seed had
  grown to ten times the library's images.
- **`scripts/sentinel refresh`** publishes the same stores from a checkout
  whose tree is master's, without running anything, under the last green
  run's manifest. The gate over a store that matches master replays in
  seconds; over a seed some dozens of commits behind it elaborates every
  module master changed and every module those changes keep from being
  moved, in each fresh container again. A session that has just run a lane
  over master holds exactly the images the next container needs.
