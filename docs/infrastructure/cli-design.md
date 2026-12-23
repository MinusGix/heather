# The `heather` command line: one grammar, one event stream, a visible verdict

Status: **proposal, 2026-12-11; direction accepted and its open questions
decided by Minus the same day (§13).** §11.1 says what was built, all of it in the
previous toolchain (tag `legacy-final-2026-12`). The commands of today are in the
[CLI guide](../../crates/k1-cli/README.md), and what was kept is in
[projects](projects-and-packaging-design.md). Tracker: [cli/frontend-redesign](../../issues/cli-frontend-redesign.md).

The `heather` binary grew one subcommand at a time, each with its own
hand-written parser, and the repository grew a second front door beside it
(`scripts/*`) plus about sixty `HEATHER_*` environment variables. Each piece
was reasonable when it landed. Together they make an interface that agents and
humans learn from `CLAUDE.md` and memory rather than from the tool itself.
`CLAUDE.md`'s hard rails exist partly because the tool does not enforce them.

This document proposes a frontend modelled on Cargo and rustc where they are
good: noun-verb commands, rustc-style diagnostics, `--message-format json`,
`-Z` for unstable switches, `--explain`. It goes further where a proof
checker driven mostly by agents needs it:

1. **One declared grammar.** Each command is a table entry. The parser, the
   help, the completions, the daemon's forwarding and a machine-readable spec
   (`heather help --json`) all come from that table.
2. **One event stream, three renderings.** Each run emits typed events. They
   render as human output, as one line per diagnostic, or as versioned JSONL.
   Diagnostics carry stable codes, with `heather explain <code>` for each.
3. **The verdict is data, and it is always shown.** The existing rule that
   "a green partial check must never read like a green full check" becomes a
   typed *assurance* record. Every rendering prints it. Anything that weakens
   it has to be written on the command line.
4. **Every run leaves a record.** Output on screen is bounded. The full
   detail of a slow run stays on disk, where `heather show run:last` can read
   it back without running the check again.
5. **The environment is explicit.** A workspace manifest sets search paths,
   default resource rails and repository tasks. `-Z` takes over the switches
   that change meaning, `--trace` takes over the ones that only print more,
   and `heather env` shows every effective setting and where it came from.

The premise is the one [ai-facing-tooling](../../issues/ai-facing-tooling.md)
states: Heather is in no training data, so the tooling is the whole
interface. This proposal is the command-line half of that issue's thesis. Its
loop primitive (`heather check --json`) appears here as phase 1 (§11).

---

## 1. What exists today

These are verified against `crates/cli/src` at `8242d54`.

### 1.1 Parsing

- **Nineteen subcommands**, dispatched by string compare in `main.rs::run`.
  Apart from `check`, `obligations` and `axioms`, which share one parser,
  each has its own. The flags they accept have drifted apart:
  - `--json` is a switch for `obligations`, `axioms` and `audit-obj`, but
    takes a file argument for `probe`.
  - `--timings` and `--item-timings` are the same flag (`main.rs`, "the
    spelling the native commands grew first").
  - `eval --limit <n>` caps how many nodes are printed. The global
    `--limits <spec>` sets resource rails. The two names differ by one
    letter and mean unrelated things.
  - `--cache-dir` implies `--cache` for `check`. The native commands accept
    `--cache-dir` but not `--cache`.
  - `-o` and `--output` are accepted by `export-k0` and `lift-obj`. The other
    commands accept only `-o`.
  - `--world` is "accepted and ignored". `--build-worker` is an internal
    process protocol ("not for a command line: the scheduler starts it"),
    yet it sits on the public surface.
- **Flags are parsed twice.** `daemon::try_client_fast_path` scans the
  `check` and native command lines before `main` does. It has its own list of
  flags that force a local run (`--limits`, `--build-*`, `--fix`, …), and a
  second list of sixteen environment variables that do the same
  (`has_process_scoped_env`). Neither list is derived from anything, so a new
  flag or variable that should force a local run has to be added to both by
  hand. `HEATHER_KERNEL_WORKERS` and `HEATHER_CONV_MISS_TRACE`, for example,
  are on neither list.
- **Help.** Only `probe`, `export-k0` and `daemon` understand `--help`.
  `heather check --help` fails with ``unknown option `--help` `` and prints
  the 22-line `USAGE` string. Every usage error prints that same string, so
  the line that says what went wrong is the first of 23.
- **Typos are not caught helpfully.** A mistyped flag gets "unknown option"
  and the full usage dump. Nothing says "did you mean".
- **The default search path depends on the working directory.** `lib/std`
  and `lib` are added only if they exist relative to the process's cwd
  (`parse_check_args_in`), so the same command behaves differently when run
  from a subdirectory.

### 1.2 Configuration

About sixty distinct `HEATHER_*` names appear in `crates/` and `scripts/`.
In a first, unverified classification they fall into five groups, and
nothing marks which group a variable belongs to:

| kind | examples | changes a verdict or an artifact? |
|---|---|---|
| presentation | `NO_COLOR` | no |
| resources and placement | `HEATHER_LIMITS`, `HEATHER_KERNEL_WORKERS`, `HEATHER_MODULE_WORKERS`, `HEATHER_DAEMON_*`, `HEATHER_CACHE_DIR`, `HEATHER_LIB_DIR`, `HEATHER_TIMINGS_DIR` | no |
| tracing (prints more, changes nothing) | `HEATHER_READ_TRACE`, `HEATHER_READ_PROFILE`, `HEATHER_OPTIMIZE_TRACE`, `HEATHER_CONV_MISS_TRACE`, `HEATHER_CONV_QUERY_TRACE`, `HEATHER_SAT_TRACE`, `HEATHER_TACTIC_PROFILE`, `HEATHER_LEXER_REPORT`, `HEATHER_RELOCATION_DEBUG`, `HEATHER_IMAGE_ATTRIBUTION`, … | no |
| semantics selection | `HEATHER_READS`, `HEATHER_LEXER`, `HEATHER_SEMANTIC_IMAGES`, `HEATHER_OPTIMIZE`, `HEATHER_ELF_ALLOCATOR`, `HEATHER_KERNEL_SELF_CHECKS`, `HEATHER_MERKLE_SHARE` | **can** |
| test harness | `HEATHER_SUITE_*`, `HEATHER_SIM_*`, `HEATHER_PR_*`, `HEATHER_TEST_TIMES` | n/a (scripts only) |

None of the variables in the fourth row show up in a run's output, so two
transcripts can show the same command line and different behaviour.

### 1.3 Output

- **Results are prose.** For example: `path: ok (cache) — N declarations
  kernel/checked, M accepted from cache, K semantic modules replayed (J
  moved onto a changed dependency world) (I vouched for whole), L
  declarations replayed after an edit`. That is the right content in a form
  that can only be parsed with a regex.
- **Diagnostics are strings.** `ElabError::Elab { msg: String, span }`
  carries no code, no structured notes and no machine-applicable
  suggestions; lints do carry `LintFix`. The renderer exists twice, in
  `crates/elab/src/lib.rs::headed/snippet` and in `diagnostics.rs`.
- **There is no machine-readable check.** `obligations --json` and
  `axioms --json` exist. `check --json`, which ai-facing-tooling names as
  the loop primitive, does not.
- **Timing tables have fifty-odd positional columns**, which is why
  `scripts/timings` exists ("reading it by hand — counting columns —").
- **A run stopped by a resource rail reports almost nothing.** It reads as
  `signal 9` or an abort ([limits-flag](../../issues/limits-flag.md), "Left").

### 1.4 Two front doors

`heather` is the user tool. `scripts/` holds about forty development tools in
bash, Python and Node, among them `test`, `fmt`, `issue`, `timings`, `perf`,
`bench*`, `linked` and `lib-closures`. Each of these has its own help
convention, or none. An agent finds out which tool to use from `CLAUDE.md`.

### 1.5 What is already right, and stays

- The ok line already labels a cache-assisted result (`ok (cache)`). The
  rule behind it, the Coq `vos` lesson, is the most important property of the
  current CLI. This proposal makes that rule structural.
- Exit codes 0, 1 and 2 (diagnostics, usage, I/O).
- Plain output byte for byte when the stream is redirected, `NO_COLOR` is set
  or `TERM=dumb`.
- `--limits` on the binary rather than a shell `ulimit`.
- Diagnostics in rustc's layout with `-->` locations and carets.
- No dependencies for parsing (`issues/dependency-policy.md`).

---

## 2. Principles

1. **One source of truth per fact.** Each flag is declared once. The parser,
   the help, the completions, the JSON spec, the decision whether the daemon
   may serve a run, and the documentation check all read that declaration.
2. **Anything that weakens a verdict is visible.** A setting that can change
   what "ok" means has to be on the command line, either as a flag or as a
   named profile. Configuration files and the environment may change only
   presentation, resources and locations. If a semantics-changing variable is
   still set in the environment for harness compatibility, the assurance
   record echoes it.
3. **The verdict is data.** Each renderer prints the same assurance record.
   No renderer can hide it.
4. **Output is bounded and nothing is lost.** The terminal shows a summary
   sized for a person or an agent's context window, the run record keeps
   everything, and every truncation says how to fetch the rest.
5. **Never block on a human.** No prompts, no pager, no spinner when stdout is
   not a terminal. Commands that write files support `--dry-run` and `--diff`.
6. **Deterministic by default.** Diagnostics come out in a stable order
   (module topological order, then file, then offset). There are no
   timestamps or worker interleavings in the default output. Identifiers are
   stable across runs.
7. **Every failure says what to do next.** A failure carries `help:` lines
   for people and a structured `next` field for agents.
8. **Rails live in the tool, not in folklore.** Whatever `CLAUDE.md` has to
   say as a rule ("cap every run with `--limits`") should be a default the
   tool applies inside the workspace.

---

## 3. The command tree

Commands become noun-verb groups. The everyday verbs stay at the top level,
and plumbing moves under a group. Every current spelling stays as a hidden
alias (§11.3).

```text
EVERYDAY
  heather check   [TARGET...]          elaborate and kernel/check            (today: check)
  heather goals   [TARGET...]          open holes with their decoded contexts (new)
  heather eval    TERM [--in FILE]     evaluate a closed term                 (today: eval)
  heather fmt     [PATH...]            format Heather source                  (today: fmt)
  heather fix     [TARGET...]          apply machine-applicable suggestions   (today: check --fix)
  heather watch   [TARGET...]          re-check on change                     (today: watch)
  heather build   FILE::FN             compile an `owned fn` (--emit asm,elf,report)  (today: compile-owned)
  heather run     FILE::FN [-- ARGS]   build and run it                       (today: compile-owned --run --arg)

UNDERSTAND
  heather show    NAME | RUN-REF       a declaration's signature, definition site, axioms; or a stored run
  heather search  QUERY                type-directed lemma search             (lemma-selection-and-search)
  heather ctx     MODULE               a module's signatures without proofs, sized for a context window
  heather axioms  NAME                 axiom footprint                        (today: axioms)
  heather obligations [TARGET...]      obligation-bearing fields              (today: obligations)
  heather explain CODE                 what a diagnostic means and what usually fixes it
  heather env                          every effective setting and its source
  heather help    [COMMAND | TOPIC]    help; `--json` gives the whole spec

NATIVE AND OBJECT CODE
  heather native x86      FILE FN -o OUT.s     legacy `runtime fn`        (today: compile-x86)
  heather native elf      FILE [PROG] -o OUT                              (today: write-elf)
  heather native reflect  FILE FN -o OUT.hthr                             (today: reflect)
  heather native warm     FILE...                                         (today: warm-native)
  heather native exports  DIR                                             (today: linked-exports)
  heather obj lift        FILE.o SYMBOL                                   (today: lift-obj)
  heather obj audit       FILE.o | DIR...                                 (today: audit-obj)

EXPORT
  heather export k0       PATH...                                         (today: export-k0)
  heather export web      PATH... -o DIR                                  (today: web-bundle)

SERVICES AND DEVELOPMENT
  heather daemon  start | status | stop                                   (today: daemon)
  heather dev     probe | sat | lexer-report | ...                        (today: probe, sat; maintainer tools)
  heather x       TASK [ARGS...]       repository tasks; see §9           (today: scripts/*)
```

Notes:

- **`build` and `run` go to `owned fn`.** `CLAUDE.md` names `owned fn` as the
  target surface for compiled Heather, so the short verbs belong to it.
  `runtime fn` keeps working under `native x86`. `--emit asm,elf,report`
  follows rustc's `--emit`, and replaces `--asm`, `--elf` and `--report`.
- **`fix` becomes a verb.** Today `check --fix` writes files only when the
  check passes, then re-checks. That stays the behaviour; `fix --dry-run`
  and `fix --diff` are added.
- **`goals` and `show` are new but small.** `goals` is the unsolved-goal
  listing `check` already renders, available as its own query. `show` is
  needed for run records (§6.5) anyway.
- **`search` and `ctx` are reserved here.** Their owners are
  [lemma-selection-and-search](../../issues/lemma-selection-and-search.md)
  and ai-facing-tooling. This document gives them a place in the grammar and
  the output schema, not a design.
- **Internal protocols leave the public surface.** `--build-worker` becomes
  a hidden `heather __build-worker`. Double-underscore commands are excluded
  from help, completions and `help --json`.

---

## 4. Arguments

### 4.1 The grammar

The flag conventions follow Cargo's and rustc's:

- `--long value` and `--long=value` both work. Short flags combine (`-qL dir`
  is not supported, because `-L` takes a value; that follows rustc).
- `--` ends flags. Everything after it is positional or is passed to the
  program under `heather run`.
- A repeatable flag is declared repeatable. A comma list (`--only a,b`) is
  declared as a list. There are no ad hoc `split(',')` calls.
- A flag means the same thing in every command that accepts it, and takes
  the same kind of value. The spec enforces this: a flag name is declared
  once, globally, and commands opt into it.
- **Global flags** may appear anywhere: `--limits`, `--format`, `--color`,
  `-q/--quiet`, `-v/--verbose`, `-Z`, `--trace`, `--workspace`,
  `--no-daemon`.

Renames that the spec forces, each keeping the old spelling as an alias:

| today | proposed | why |
|---|---|---|
| `eval --limit N` | `eval --show-nodes N` | `--limit` sits one letter from `--limits` |
| `--item-timings` | `--timings` | they are the same flag |
| `probe --json FILE` | `probe --format json -o FILE` | `--json` is a switch everywhere else |
| `audit-obj --json` / `--tsv` | `--format json` / `--format tsv` | one output-selection flag |
| `--accept-stale-images` | `--images=accept-stale` (alias kept) | it is one value of an existing policy (`ImageFreshness`) |
| `--world DIR` | removed, warning for one release | it is already ignored |

### 4.2 Targets: one selector grammar

`check`, `goals`, `fix`, `watch`, `obligations` and `--only` each name things
to work on in their own way today. The proposal gives them one *target*
grammar:

| target | meaning | today's spelling |
|---|---|---|
| `lib/std/data/list.hthr` | a file and its import closure | same |
| `lib/std/data` | the directory's immediate `.hthr` files as one closure | same |
| `list` | a module, by name, through the one resolution judgment | (none) |
| `list::List::len_append` | one declaration over a replayed prefix | `--cache --only length_append lib/std/data/list.hthr` |
| `lib/std/data/list.hthr:103` | the declaration that contains line 103 | (none) |
| `@failed` | the declarations the last run refused | (none; pytest's `--lf`) |
| `@changed` | modules whose sources differ from `HEAD` | (none) |

A declaration target is the existing `--only` mode with its rules unchanged
([check-only-design](check-only-design.md)): it replays the prefix, publishes
nothing and labels the run. Because the target is written on the command
line, principle 2 holds. The assurance record names the selection (§6.3).

Resolution failures are diagnostics like any other:

```text
error[cli/unknown-target]: no declaration `list::List::len_apend`
  help: did you mean `list::List::len_append` (lib/std/data/list.hthr:99)?
```

### 4.3 Profiles

The inner-loop command an agent types today is

```bash
target/release/heather check --limits dev --cache --accept-stale-images --only list::List::len_append --timings f.tsv lib/std/data/list.hthr
```

With named profiles (`-P`), resource defaults from the workspace (§5.1) and
timings recorded on every run (§6.5), it becomes

```bash
heather check -P inner list::List::len_append
```

| profile | means | verdict headline |
|---|---|---|
| `exact` (default) | today's unflagged `check`: no cache, exact image policy | `ok` |
| `cached` | `--cache` | `ok (cache)` |
| `inner` | `--cache --images=accept-stale` | `ok (cache, stale images)` |

A profile is shorthand for flags, and always on the command line. **The
default profile cannot be changed by configuration**: an unflagged
`heather check` keeps meaning the merge gate, byte for byte, which is the
reason `--cache` is opt-in today. The workspace may define more profiles that
bundle presentation and resource settings, but a profile that weakens the
verdict can only be selected with `-P`, never by default.

### 4.4 Help

- `heather help`, `heather <cmd> --help` and `heather <cmd> -h` work for
  every command. `-h` prints a short summary with the common flags and two
  examples. `--help` prints every flag, grouped (Common, Cache and trust,
  Build scheduling, Output, Advanced), followed by examples.
- `heather help <topic>` covers the cross-cutting topics: `targets`,
  `profiles`, `limits`, `cache`, `assurance`, `env`, `formats`, `-Z`,
  `agents`.
- **`heather help --json`** prints the whole command spec: commands, flags,
  value kinds, defaults, aliases, profiles and diagnostic codes, with a
  `schema` version. An agent can learn the whole CLI from this one call, and
  skills and docs can be checked against it (§7.4).
- **Usage errors are diagnostics**, not usage dumps:

  ```text
  error[cli/unknown-flag]: `heather check` has no option `--acept-stale-images`
    help: did you mean `--accept-stale-images`?
    note: `heather check --help` lists its options
  ```

  "Did you mean" matches against commands, flags, profiles, targets and
  codes (Damerau–Levenshtein, as Cargo does).

---

## 5. Configuration

### 5.1 Workspace configuration: `.heather/config.toml`

The proposal adds a `.heather/config.toml` at the workspace root, matching
Cargo's `.cargo/config.toml`. `heather` finds it by walking up from the
current directory to the nearest `.heather/` directory, as Cargo does. A
`.heather/` directory also leaves the name `heather.toml` free for a future
package manifest, and gives the workspace a natural home for other local
state later. This removes the
dependence on the working directory (§1.1), and gives the repository a place
for settings that today live in `CLAUDE.md`'s rules:

```toml
# .heather/config.toml — workspace configuration, not a package manifest.
[paths]
search = ["lib/std", "lib"]           # replaces the cwd-relative default

[defaults]
limits = "dev"                        # the CLAUDE.md rail, applied inside this workspace only
kernel-workers = 8

[profile.agent]                       # presentation and resources only (principle 2)
format = "short"
max-output = "16KiB"

[x]                                   # repository tasks, §9
test   = { run = "scripts/test",    about = "Rust tests under the rails" }
issue  = { run = "scripts/issue",   about = "the repo-local issue tracker" }
timings = { run = "scripts/timings", about = "read a --timings table" }
```

The manifest's scope is deliberately small: search paths, resource and
presentation defaults, extra profiles and tasks. **Packages, versions and
dependencies are not in it.** That design belongs to the modules horizon
(`docs/language/modules-design.md` §8), and the format leaves room for it.
Outside any workspace, `heather` behaves as it does today, with no rails and
the current default search path, so users get none of the development
machinery. As with Cargo, a user-level `~/.heather/config.toml` may also
exist; it may set presentation only (colour, format), and it never makes a
directory a workspace.

`--limits` stays a flag, as [limits-flag](../../issues/limits-flag.md)
decided ("it shouldn't be in the command line" of users). The only change is
that inside this repository the rail becomes a default, so the hard rail in
`CLAUDE.md` is enforced by the tool and is no longer a reminder that agents
must remember.

### 5.2 `-Z` for switches that change meaning, `--trace` for ones that only print

- **`-Z name=value`** covers the switches that select semantics:
  `-Z reads=kernel|check`, `-Z lexer=linked`, `-Z optimize=off`,
  `-Z kernel/self-checks=sampled`, `-Z elf-allocator=both`, and so on.
  `heather help -Z` lists them. They are unstable by contract, as in rustc,
  and **each one in effect appears in the assurance record**.
- **`--trace a,b,…`** (or `HEATHER_TRACE=a,b`) replaces the separate
  `*_TRACE`, `*_PROFILE` and `*_REPORT` variables: `--trace read,optimize,
  conv/miss,tactic/profile,lexer`. Tracing never changes a verdict, so it may
  come from the environment. It writes to stderr in human mode, or as
  `trace` events in JSON mode. For a tactic evaluated on the machine,
  `--trace tactic/profile` reports cumulative machine steps across all
  resumptions. These exclude host work and are separate from kernel
  checking steps. Native, kernel and fallback runs omit this count.
- **The old variables remain for one release cycle.** Reading one sets the
  corresponding `-Z` or trace option, and in a run where that is
  semantics-selecting, the assurance record says `-Z lexer=linked (from
  HEATHER_LEXER)`. Test harnesses that set them keep working.

### 5.3 `heather env`

```text
$ heather env
workspace       /home/user/heather                     .heather/config.toml
search-path     lib/std, lib                           .heather/config.toml [paths]
limits          memory=8G,cpu=120,core=0               .heather/config.toml [defaults]
kernel/workers  8                                      default
cache-dir       /home/user/.cache/heather              HEATHER_CACHE_DIR
support-dir     /home/user/heather/lib                 <cwd>/lib (discovery rule 4)
daemon          running, pid 41822, socket /run/...    discovered
format          short                                  HEATHER_FORMAT
-Z lexer        linked                                 HEATHER_LEXER   ← changes meaning
```

`heather env --json` is the same table as data. It is also what the daemon
receives (§5.4).

### 5.4 The daemon is served a resolved configuration

The client resolves flags, manifest and environment into one typed
`Effective` value, then sends it to the daemon along with the targets. The
daemon either serves that configuration exactly or declines with a reason,
and the client then runs locally and says why when `-v` is given:

```text
note: running locally: the daemon was started with -Z lexer=rust; this run asks for linked
```

This replaces both hand-kept allow-lists in `daemon.rs`, so a new
process-scoped option needs no new code in the daemon. Whether a run was
served by the daemon goes in the assurance record, as `via daemon (warm)`.

---

## 6. Output

Every output sample in this section and the next is illustrative: the
names and line numbers are real (`lib/std/data/list.hthr`), but the failure,
the message texts and the byte offsets are invented for the example.

### 6.1 One event model

Every command produces a stream of typed events. Renderers consume it, and
`println!` disappears from command logic.

```text
run-start     argv, effective configuration, run id, schema version
module        name, path, outcome (elaborated | replayed | stale-replayed | cached | failed), cost
diagnostic    see 6.2
goal          an open hole: name, span, context, target type (decoded)
artifact      a file written: path, kind (asm | elf | k0 | hthr | tsv), bytes, hash
trace         a --trace channel's line
progress      (TTY only; never in JSON unless --progress)
verdict       status, assurance record (6.3), counts, exit code, run record path
```

In JSON these are emitted as **JSONL on stdout**, one event per line, each
with `"v": 1`, which is the `heather-events` schema. Streaming matters
because a run stopped by a rail has already emitted the events of everything
that finished.

The same diagnostic and goal payloads are what `crates/lsp` publishes as
`Diagnostic.code`, `relatedInformation` and `data`. ai-facing-tooling asks
for exactly this ("the two share the serialization").

### 6.2 Diagnostics

```json
{"v":1,"event":"diagnostic","id":"d3","severity":"error","code":"conv/mismatch",
 "message":"the two sides do not convert",
 "decl":"list::List::len_append","module":"list",
 "primary":{"file":"lib/std/data/list.hthr","line":103,"col":16,"end_line":103,"end_col":20,"byte":[3921,3925],
            "label":"expected `ys.len() = 0 + ys.len()`"},
 "secondary":[],
 "notes":[{"kind":"divergence","text":"the right side does not reduce: `0 + ys.len()` is stuck on `ys.len()`",
           "data":{"stuck":"0 + ys.len()","on":"ys.len()"}}],
 "suggestions":[{"applicability":"maybe","message":"close it with `add_left_zero`",
                 "edits":[{"file":"lib/std/data/list.hthr","byte":[3921,3925],"replace":"sym(ys.len().add_left_zero())"}]}],
 "next":[{"cmd":"heather explain conv/mismatch","why":"what this code means"}],
 "elided":null}
```

**Codes are readable names, not numbers.** Examples are `conv/mismatch`,
`resolve/unbound`, `resolve/ambiguous`, `tactic/omega-stuck`,
`kernel/refused`, `parse/unexpected`, `lint/<lint/name>`,
`native/placement-refused`, `rail/cpu`, `cli/unknown-flag`. rustc's `E0308`
has to be looked up. `conv/mismatch` tells a reader, human or model, roughly
what happened, and is just as easy to search for. A code is a family and a
name joined by `/`; each part is lowercase words joined by dashes. The family
comes first (`conv`, `resolve`, `tactic`, `kernel`, `parse`, `lint`,
`native`, `rail`, `cli`, `elab`), so `--deny 'lint/*'` and
`--allow lint/unused-hypothesis` mean what they look like, and an
explanation page lives at the same path (`docs/diagnostics/conv/mismatch.md`).
A renamed code keeps its old name as a permanent alias.

**Getting there incrementally.** `ElabError::Elab` gains a `code` field.
Messages that are not yet classified get `elab/unclassified`, and
`heather x census codes` counts them, so the migration can go by frequency.
Classification never changes a message's text, so the elaborator's tests do
not churn.

**Suggestions have applicability**, as rustc's do: `machine` (safe to apply
unattended), `maybe` (apply, then re-check), or `hint` (prose only).
`heather fix` applies `machine` suggestions by default, `--maybe` adds the
second kind, and `--code <name>` restricts which codes it applies. Today's
`LintFix` path becomes the `machine` case.

**`heather explain <code>`** prints a short page: what the code means, the
usual causes and the usual fix, with links to the owning section of
`docs/proof-guide.md` or `docs/proof-patterns.md`, and to open issues
labelled with the code. A known workaround that an issue tracks shows up
with its issue and status. The pages live in `docs/diagnostics/<code>.md`;
a test fails if a code is emitted with no page, or if a page names a code
that is never emitted.

**Sizes are bounded.** A kernel term in a diagnostic is printed to a budget.
What exceeds the budget is elided with a count and a fetch command:

```text
  = note: kernel term elided (48 KiB); `heather show run:last#d3 --full`
```

This follows the existing project norms ("error-path diagnostics never spell
a whnf"; budget-bounded divergence traces), and makes the budget a setting
of the renderer.

### 6.3 The assurance record

The ok line's prose becomes a typed record. Every renderer prints it:

```json
{"status":"ok","headline":"ok (cache, stale images)",
 "declarations":{"kernel_checked":40,"from_cache":171,"replayed":0,"skipped":0,"expected_refusals":0},
 "modules":{"elaborated":1,"replayed":11,"stale_replayed":11,"moved_onto_changed_world":0,"vouched_whole":0},
 "selection":null,
 "images":"accept-stale","profile":"inner",
 "z":[],"z_from_env":[],
 "axioms":[],
 "served_by":"daemon (warm)"}
```

**Headline rule:** the headline names every way in which this run is weaker
than an unflagged exact check, from strongest effect to weakest:
`ok (only list::List::len_append; cache, stale images; -Z lexer=linked)`.
A bare `ok` means exactly what it means today. The same rule applies to a
failed run: `FAILED (cache)`.

This adds no trust semantics. It is the current ok line's content, typed,
plus the things that today are invisible: `-Z` options and switches that came
from the environment.

### 6.4 Three renderers

`--format human|short|json`. The default is `human`, and `HEATHER_FORMAT`
may set the default because a format never changes a verdict.

**Whether stdout is a terminal never changes the format or the content.** An
agent's run and a person's reproduction of it print the same lines. A
terminal changes only styling: the human renderer adds colour (as it does
today) and may use nicer glyphs, such as Unicode gutters, `·` separators
and bold headings. Redirected, `NO_COLOR` or `TERM=dumb` output stays the
plain ASCII rendering of the same text, byte for byte. `--color
always|never|auto` overrides the choice.

**human.** Today's rustc layout, with codes, labels and the assurance footer:

```text
error[conv/mismatch]: the two sides do not convert
   --> lib/std/data/list.hthr:103:16
    |
103 |         Nil => refl,
    |                ^^^^ expected `ys.len() = 0 + ys.len()`
    |
    = note: the right side does not reduce: `0 + ys.len()` is stuck on `ys.len()`
    = help: close it with `sym(ys.len().add_left_zero())`
    = help: `heather explain conv/mismatch`
   in list::List::len_append

FAILED (cache, stale images)  list: 1 error · 40 kernel/checked · 171 from cache · 11 modules replayed
  run r-7f3a — `heather show run:last` for everything above in full
```

**short.** One line per diagnostic and a verdict line. It is grep-friendly
and the cheapest rendering for an agent's context window:

```text
lib/std/data/list.hthr:103:16: error[conv/mismatch] list::List::len_append: the two sides do not convert (d3; 1 note, 1 suggestion)
FAILED (cache, stale images) 1 error, 0 warnings; 40 kernel/checked, 171 from cache, 11 modules replayed; run r-7f3a
```

**json.** The event stream of §6.1.

Selection and truncation: `--max-output <size>` (the agent profile in
§5.1 sets 16 KiB) caps the rendered body. The verdict line is always
printed, whatever the cap. A tail line says what was cut and gives the
command to fetch it. Diagnostics are ordered deterministically (principle 6),
so a cap always cuts the same lines.

### 6.5 Run records

Every run writes `target/heather/runs/<id>/`, which holds:

- `cmd.json`: argv and the effective configuration;
- `events.jsonl`: the full, unbounded event stream;
- `timings.tsv` and `timings.open.tsv`: always recorded. The scope machinery
  already runs, and writing a table is cheap next to a check;
- artifacts that were not asked to be kept: the unchecked certificate of a
  `native x86` run stopped at a rail, `probe` reports.

The last 20 records are retained (configurable). They are per worktree,
under `target/`, and never shared through `HEATHER_CACHE_DIR`, which matches
`CLAUDE.md`'s worktree rail.

References: `run:last`, `run:-2`, `run:r-7f3a`, `run:last#d3` (one
diagnostic), and `run:last#goals`.

```bash
heather show run:last                 # human rendering, unbounded
heather show run:last#d3 --full       # one diagnostic, no elision
heather show run:last --format json   # replay the event stream
heather show run:last --timings --top 20   # what scripts/timings does today
```

**Why this matters.** A library check takes minutes. An agent that sees a
truncated diagnostic today either reruns the check with a flag that adds
detail, at the full cost, or never sees the detail. With records, every
expensive fact is computed once and can be fetched as often as needed.
`@failed` (§4.2) also reads these records.

### 6.6 Separating stdout and stderr

- **stdout** carries the command's product: the event stream in JSON mode;
  diagnostics and the verdict in human and short modes; `eval`'s value;
  `show`'s page.
- **stderr** carries progress (TTY only), deprecation notices for old
  aliases, and trace channels in human mode.

Today diagnostics go to stderr and ok lines to stdout. Moving both to stdout
is the only change in this proposal that breaks existing behaviour, so it
waits for the alias phase (§11.3) and stays behind a flag until the test
fixtures move.

---

## 7. Agents specifically

Each point above helps agents. This section collects what is specific to
them.

### 7.1 The loop, before and after

Before, as `CLAUDE.md` teaches it today:

```bash
target/release/heather check --limits dev --cache --accept-stale-images --only list::List::len_append --timings f.tsv lib/std/data/list.hthr
scripts/timings f.tsv            # if it was slow
```

After:

```bash
heather check -P inner list::List::len_append
heather show run:last --timings  # if it was slow; nothing reruns
heather fix @failed --maybe --diff   # review a suggested edit before taking it
heather check -P inner @failed
```

### 7.2 `heather help agents`

This is a compact page (under 150 lines) generated from the spec, plus a
curated part: the loop above, the profiles, how to read the assurance line,
`run:` references, `explain`, the rails the workspace enforces, and when to
use `heather x test`. It replaces the procedural half of `CLAUDE.md` §2.
`CLAUDE.md` keeps the policy ("prefer Heather theorems over Rust tests"),
and the mechanics come from the tool, so the two cannot drift apart.

[agent-skills-pack](../../issues/agent-skills-pack.md)'s `heather-diagnose`
skill then shrinks to: use `explain`, use `show run:`, read the assurance
line.

### 7.3 Next actions

Every failure verdict carries `next`: a short, ranked list of commands that
would make progress, each with a reason. Examples:

- `heather check -P inner @failed`, after a multi-module failure;
- `heather show run:last#d3 --full`, when something was elided;
- `--limits dev,cpu=600`, after a CPU rail stop on a declaration whose last
  recorded time was close to the rail;
- `heather explain tactic/omega-stuck`.

The human renderer prints these as `help:` lines. JSON carries them as data.
Suggestions are advisory and come from the elaborator, which is untrusted,
so a wrong one costs a rerun and nothing more. This is ai-facing-tooling's
"the kernel is the judge", applied to the CLI.

### 7.4 Documentation and skills are checked against the spec

Docs, `CLAUDE.md` and skills are full of `heather …` command lines. A test
(`heather x lint/docs`, run in the PR lane) extracts every fenced
`heather …` line from `docs/`, `*.md` at the root and `.claude/skills/`, and
parses it with the real spec, without running it. A renamed flag then fails
the build where it is still documented, instead of misleading an agent weeks
later. Old aliases are accepted with a warning, so the migration can go doc
by doc.

### 7.5 Scratch checks without a file

Agents often want to know whether a statement elaborates before deciding
where it belongs. Like `python -c`, `heather check -e`:

```bash
heather check -e 'theorem t(): Cons(1, Nil<Nat>).len() = 1 { refl }' --import list
echo 'theorem t(): ...' | heather check - --import list
```

The source is checked as an anonymous module that imports what `--import`
names. Diagnostics point into `<stdin>` or `<-e>`. Nothing is published to
the cache, as with `--only`.

### 7.6 Cost forecasting: `--plan`

Today's `--unbuilt` (list the modules without an image and exit 1) becomes a
general dry run:

```text
$ heather check --plan -P exact lib/std
plan: 312 modules — 0 replayed, 312 elaborated (exact image policy; this compiler build has no images)
      last recorded cost: ~41 CPU-min at 8 kernel workers; the CPU rail (120 s) would stop it
help: `-P inner` replays 309 stale images (kernel/rechecked); est. ~3 CPU-min
```

The estimate comes from earlier run records. It is labelled as an estimate
and never changes a verdict. Before starting a long check, an agent can see
that the check will hit the rail, and choose to narrow the targets instead.

---

## 8. Process failures

### 8.1 Exit codes

The existing codes keep their meanings. Three are added:

| code | meaning |
|---|---|
| 0 | ok (headline may still qualify it; read the assurance record) |
| 1 | diagnostics: something was refused |
| 2 | usage or I/O error, or the run could not start |
| 3 | stopped at a resource rail (`rail/cpu`, `rail/memory`) |
| 4 | internal compiler error (a panic), with a request to file it |
| 130 | interrupted (SIGINT), with partial events already emitted |

### 8.2 A supervisor process that reports rail stops

`one_malloc_arena` already re-runs the binary once to set
`MALLOC_ARENA_MAX`. The proposal turns that `exec` into a spawn. The parent
becomes a thin supervisor, about 100 lines and allocation-free after start.
It:

1. sets the child's rlimits with `prlimit` before the child does any work.
   This fixes the "a memory limit below what it reserves before `main`
   crashes rather than refuses" problem listed under limits-flag;
2. waits, then classifies the exit: `SIGXCPU`/`SIGKILL` at the CPU rail
   (the soft limit set a few seconds under the hard one), or an abort with
   `RLIMIT_AS` exhausted;
3. reads the child's live open-scope table (`timings.open.tsv` in the run
   record, §6.5) and reports what was running:

```text
error[rail/cpu]: stopped at the CPU rail (120 CPU-s, from .heather/config.toml [defaults])
   --> while kernel/checking supremum::IsSup::unique (lib/std/analysis/supremum.hthr:81)
    = note: 211 declarations finished; their events are in run r-91c2
    = help: if this declaration is expected to be slow: --limits dev,cpu=600
```

With `--no-supervisor`, or when the daemon serves the run, the behaviour is
what it is today.

---

## 9. `heather x`: one front door for repository tasks

`heather x <task>` runs a task declared in the manifest's `[x]` table. It
borrows Cargo's `xtask` convention, without making the tasks Rust. Tasks are
only visible inside the workspace.

```text
$ heather x
test      Rust tests under the rails            (scripts/test)
fmt       format .hthr sources                  (scripts/fmt)
issue     the repo-local issue tracker          (scripts/issue)
timings   read a --timings table                (scripts/timings)
perf      A/B performance measurement           (scripts/perf)
linked    regenerate crates/linked              (scripts/linked)
closures  check `// lib-closure:` lists         (scripts/lib-closures)
lint/docs check command lines in docs (§7.4)    (built in)
```

- **The scripts stay where they are.** `heather x` only dispatches. Their
  `--help` output becomes reachable as `heather x test --help`.
- **Tasks are rails too.** `heather x test` is the only advertised way to
  run Rust tests, which mirrors `CLAUDE.md`'s first hard rail. Bare `cargo
  test` cannot be blocked, but `heather help agents` and `heather x` give an
  agent the right path with no prior knowledge.
- **Task lists are data.** `heather help --json` includes the `[x]` table,
  so an agent can find the repository's tools with the same call it uses to
  find the compiler's.

---

## 10. The parser: build it, don't buy it

`clap` would provide most of the parsing. It is not proposed, for three
reasons:

1. **The spec itself is the product.** The table must be data that
   `help --json`, the daemon's decision, `lint/docs` and the docs generator
   all read. clap's model can be walked but not serialized. Owning the table
   keeps the schema stable.
2. **The dependency policy** keeps the workspace above the kernel
   dependency-light (`main.rs` header, `issues/dependency-policy.md`), and
   clap's compile time lands on every build of `heather`.
3. **The engine is small.** Declarative tables, a tokenizer for
   `--x=v`/`--x v`/`--`, typed value parsers, and edit-distance suggestions
   come to an estimated 600–900 lines, far fewer than the hand-written
   parsers they replace.

Sketch (`crates/cli/src/args/`):

```rust
pub struct Flag { name: &'static str, short: Option<char>, value: Value, repeat: Repeat,
                  scope: Scope /* Global | Command */, group: Group, help: &'static str,
                  effect: Effect /* Presentation | Resources | Location | Selects | Weakens */,
                  aliases: &'static [Alias] }
pub struct Command { path: &'static [&'static str], flags: &'static [FlagRef],
                     positionals: &'static [Positional], about: &'static str,
                     examples: &'static [&'static str], hidden: bool, daemon: Daemon }
```

`Effect` is the one field that ties this together. It drives principle 2
(only `Presentation`, `Resources` and `Location` may come from configuration
or the environment), the assurance headline (every `Weakens` and `Selects`
flag in effect is named), and the daemon's decision (`Daemon::Serves` or
`Daemon::LocalIf(effects)`). One table answers all three questions, where
three hand-kept lists answer them today.

If the dependency-policy round ever admits a small lexer such as `lexopt`,
it can replace the tokenizer underneath without changing anything above it.

---

## 11. Phasing

Each phase is shippable alone, keeps every existing command line working,
and is ordered by value per unit of risk.

### 11.1 Phases

| phase | content | user-visible change |
|---|---|---|
| **P0 — spec engine** | `args/` engine. Port all 19 commands onto it with **identical flags** (pure refactor: today's `crates/cli/tests` must pass unchanged). The daemon fast path reads the spec. `--help` everywhere, did-you-mean, usage errors as one-diagnostic output. `help --json`. `x lint/docs`. | help works; typo errors are short |
| **P1 — events and codes** | Event model; `--format json\|short\|human` for `check`, `goals`, `obligations`, `axioms`; `code` on `ElabError` with `elab/unclassified` fallback; `explain` with the first ~20 pages; the assurance record (content identical to today's ok line); LSP publishes codes. | **`check --json`** (ai-facing-tooling's loop primitive); codes in output |
| **P2 — configuration** | `.heather/config.toml` (paths, defaults, profiles, `[x]`); `heather env`; `-Z` and `--trace` with the old variables as aliases; the daemon receives `Effective` | rails by default in the repo; `-P inner`; `heather env` |
| **P3 — records and rails** | run records; `show run:`; `--max-output`; `@failed`; the rail diagnostics (in-process, §11.1.4); exit codes 3, 4 and 130 | bounded output; nothing lost; rail stops explained |
| **P4 — the tree** | noun-verb names with old names as aliases; `build`/`run`/`fix` verbs; target selectors; `-e`/stdin; `--plan`; `goals`; `help agents` | new names; old ones warn |
| **P5 — understanding** | `search`, `ctx` (owned by their issues; this proposal provides the slot and the schema) | |

P0 and P1 should come first. P0 is a refactor that the rest depends on.
P1 is the piece agents gain most from and the one the tracker already asks
for.

### 11.1.1 Status of P0 (2026-12-11)

Landed (`crates/cli/src/args/`):

- **The spec.** All 19 commands, every flag each one accepted, and the
  environment variables the binary reads are declared in `args/spec.rs`.
  Each flag carries its arity, group, effect and daemon policy. The flag
  sets were read off the parsers, so no command line that worked was refused.
  Where commands share `check`'s parser, they keep accepting its flags.
- **The front door** (`args::front_door`, the first thing `main` does). It
  refuses unknown commands and options, missing values and argument counts
  with `cli/*`-coded diagnostics and a did-you-mean, in place of the usage
  dump. It answers `help`, `--help`, `-h`, `help --json`, `help env`,
  `help limits` and `--version`. It hands the rest on in one spelling:
  aliases resolved (`--item-timings` becomes `--timings`, `-o` becomes
  `--asm` for `compile-owned`), `--x=v` becomes `--x v`, `-L<dir>` becomes
  `-L <dir>`, and leading global flags are moved after the command.
- **The daemon's questions.** Which flags force a local run, which take a
  value, and which variables are process-scoped are read from the spec.
  The native fast path's hand list had already drifted: it lacked
  `--arena` and `--through`.
- **`check`'s parser** (shared by `obligations`, `axioms`, `watch`,
  `web-bundle` and the daemon) reads words through `args::read`. Only the
  meaning of each flag stays in `main.rs`.
- **The docs lint** (`crates/cli/tests/cli_spec.rs`). Every `heather …` line
  in the docs and agent notes is parsed by the real front door. It found two
  flags that were never real (`--check-meaning`, which landed as
  `--meaning-check`, and a proposed `--materialize-all`).

Left for P0's completion: the other commands' parsers still read the
canonical words themselves. Each should move onto `args::read` as `check`'s
did, deleting its own token loop and its hand-kept `USAGE` string. Today the
front door makes any undeclared flag unreachable, so the spec is already the
surface; what is left is to delete the duplicated syntax.

### 11.1.2 Status of P1 (2026-12-11)

Landed:

- **Codes** (`crates/elab/src/codes.rs`). Every `ElabError` and `Warning`
  has a `code()`: by variant where that says enough (`parse/syntax`,
  `conv/mismatch` for a `NotConvertible` or `HeadMismatch` refusal,
  `elab/unsolved-goals`, `resolve/no-instance`), and otherwise by the
  message's opening words (`resolve/unbound`, `elab/type-mismatch`,
  `tactic/<name>` for a tactic's report, `termination/unproved`). §6.2
  planned a `code` field on `ElabError::Elab`; classification came first
  because the elaborator builds that variant in hundreds of places, and a
  field can follow where a site wants a code its words do not show.
  Loading failures are `load/*`, `check`'s own refusals `check/*`.
  Unrecognised messages are `elab/unclassified`.
- **Coded headings everywhere.** `render_snippet` heads a diagnostic
  `error[<code>]:` / `warning[<code>]:`, so every command that prints one
  shows its code, and a run-level error (`--only` naming nothing, a
  forbidden axiom, an import cycle) is one coded line. The `-->` column now
  counts characters, as the caret line under it always did (it counted
  bytes, so a line with `→` before the span was reported too far right).
- **The event stream** (`crates/cli/src/report.rs`). `check` reports
  notices, diagnostics, a verdict per target and an end through one
  `Reporter`, which the process and the daemon share (the daemon had its
  own copy of the reporting and of the `ok` line). `--format human|short|json`
  picks the renderer; `--json` is `--format json`. Human output is what it
  was apart from the codes. Short and JSON go to stdout. A JSON diagnostic
  carries its code, position (line, column, byte range), repeat count and
  rendering. An unsolved-goal diagnostic also carries each goal's name,
  statement and context.
- **The assurance record**: the `verdict` event types the `ok` line
  (headline, counts, cache counts, `--only`, image freshness, who served
  it) and adds the `HEATHER_*` variables set that weaken or select. The
  human `ok` line is rendered from the record and reads as before.
- **`heather explain`**, with 22 pages in `docs/diagnostics/`: one per
  family and one per common code; a code with no page of its own prints its
  family's. `crates/cli/tests/explain.rs` holds every code to a page and
  every page to a code. `help --json` lists every code.
- **The LSP** publishes each diagnostic's code.

Left: `--format` for `obligations` and `axioms` (they keep their own
`--json`); module events (elaborated, replayed, stale) in the stream, which
today arrive only as notice text; and a census of `elab/unclassified` by
frequency, to choose the next classification rules.

### 11.1.3 Status of P2 (2026-12-12)

Landed:

- **The workspace file** (`crates/cli/src/config.rs`). `heather` reads the
  nearest `.heather/config.toml` above the working directory, through a
  reader of the TOML subset the tables need (the crate takes no
  dependencies). A workspace is marked by the *file*, not by a bare
  `.heather/` as §5.1 first said: the declaration cache's default store is
  `.heather/cache` under whatever directory a `--cache` run started in, so
  the bare directory already exists in places that are not workspaces. The
  nearest file wins whole; files further up are not merged. Keys are the
  flags' names (`kernel-workers`; the `kernel/workers` of §5.1's first
  example is not a bare TOML key). A key the file has no use for, a value of
  the wrong kind, and any setting that would weaken a verdict (`cache`,
  `accept-stale-images`, `only`, …) are refused with the file's line
  (`error[cli/bad-config]`), and a file that does not read refuses every
  command, as Cargo does. `~/.heather/config.toml` may set
  `[defaults] format` only and never makes a directory a workspace.
- **What it sets.** `[paths] search` replaces the cwd-relative default
  search path of `check`, `obligations`, `axioms`, `eval`, `compile-owned`,
  `write-elf` and `export-k0` (joined to the workspace root, so a run means
  the same from any directory); `[defaults]` gives `limits`,
  `kernel-workers` and `check`'s `format` where neither the line nor the
  environment does; `[profile.<name>]` gives presentation and resource
  profiles; `[x]` tasks are read and listed by `heather env`, for `heather x`
  in P4. The checkout's own file sets the search path, `limits = "dev"`
  (CLAUDE.md's rail, now the tool's default here), an `agent` profile and
  four tasks.
- **Limits from the workspace.** `--limits` wins over `HEATHER_LIMITS`,
  which wins over the workspace default (`HEATHER_LIMITS=off`: none).
  `daemon` and `watch` take only the default's core limit: a CPU limit
  counts a process's whole life, and the daemon holds several worlds and
  runs native certifications past one run's memory rail, bounding itself by
  `HEATHER_DAEMON_SOFT_RSS_MB` instead. A railed `heather` sets
  `HEATHER_LIMITS_INHERITED` (its pid) for the processes it starts, so a
  build worker inherits its parent's `--limits dev,cpu=600` instead of
  having the default's `cpu=120` applied over it; the second start of
  `one_malloc_arena`'s re-execution has the same pid and is not taken for a
  child. The limits are now set before that re-execution (a limit survives
  `exec`). `scripts/test`, `perf`, `bench-probes`, `bench-native`,
  `bench-frontend` and `showcase` run `heather` under rails of their own and
  set `HEATHER_LIMITS=off` (unless the caller set it), so their children
  behave exactly as before; `HEATHER_LIMITS=off` scopes nothing for the
  daemon's client. The CLI's test fixtures are a workspace of their own
  (`crates/cli/tests/fixtures/.heather/config.toml`, `search = []`), so the
  checkout's file does not reach them.
- **Profiles** (`-P <name>`, repeatable, before or after the command). The
  front door replaces each with its flags where it stood, so a later flag
  wins, and reads the line again: no command parser sees `-P`. Built-ins
  `exact`, `cached` and `inner` cannot be redefined, and a command without
  their flags refuses them (`error[cli/unknown-profile]`); a workspace
  profile's settings apply where the command takes them.
- **`-Z <name>=<value>` and `--trace <a,b>`** (`crates/cli/src/switches.rs`).
  `main` takes them off the line and sets the old variable each names, while
  the process has one thread, so nothing below `main` changed and the old
  variables are aliases. `-Z`: `reads`, `lexer`, `optimize`,
  `elf-allocator`, `kernel/self-checks`. Traces: sixteen, among them `read`,
  `optimize`, `conv/miss=<item>`, `tactic/profile` and `sat[=fit]`.
  `HEATHER_TRACE=a,b` is `--trace`. A bad name or value is
  `error[cli/unknown-switch]` with a "did you mean". Each `-Z` switch in
  effect, from the flag or its variable, is in every JSON verdict's `z`
  (`{"name":"lexer","value":"linked","from":"HEATHER_LEXER"}`) and, in the
  human and short formats, in a `note: this run was under -Z lexer=linked
  (from HEATHER_LEXER)` line on stderr. It is not on the `ok` line itself,
  whose shape scripts read.
- **`heather env`** (and `--json`): workspace, search path, limits, kernel
  workers, format, cache directory, daemon socket, profiles, tasks, `-Z`
  switches and traces in effect, and every other declared variable set,
  each with its source.
- **Help**: `heather help profiles`, `help -Z`, `help --trace`,
  `help config`; `help --json` lists profiles, switches and traces.

Left: the daemon still decides by its lists, now read from the spec. A run
under `-Z` or a trace runs locally because their flags and variables are
declared `Daemon::Local`, which meets §5.4's rule, but the client sends
flags rather than a resolved `Effective` value, and the daemon does not
decline with a reason. Traces go to stderr in every format; §5.2's `trace`
events in the JSON stream need the tracing sites to write through the
reporter. `probe` keeps its own search-path default. The `[x]` tasks wait
for `heather x` (P4).

### 11.1.4 Status of P3 (2026-12-12)

Landed:

- **Run records** (`crates/cli/src/runs.rs`). Every `check` inside a
  workspace writes `target/heather/runs/r-<6 hex>/`: `cmd.json` (argv, the
  working directory, the start, the pid, `heather env`'s rows as the
  settings it ran under, and the path of the `--timings` table if one was
  asked for), `events.jsonl` (every event, JSON whatever the format and
  whatever `--max-output` printed) and `end.json` (exit code, and the stop's
  code for a rail or an interrupt; a record without one was killed). The
  newest 20 are kept: `[runs] keep = <n>` (0: none) or `HEATHER_RUNS=off`.
  Two departures from §6.5: nothing is recorded outside a workspace, and
  the timings table is not always written — the scope machinery does not
  run unless asked, and the live table costs a write per scope — so the
  record points at the table a run was asked for. `--build-jobs`' workers
  and `--unbuilt` keep no record; the daemon records the runs it serves, in
  the client's workspace. `scripts/test` sets `HEATHER_RUNS=off`.
- **Diagnostic ids.** Each diagnostic of a run is numbered (`d1`, `d2`,
  …). A JSON diagnostic carries its `id`, a one-line `summary` (the short
  format's text) and, for an error inside a top-level declaration, its
  `module` and `decl`; a short-format line ends with ` (d3)`. The end event
  names the run.
- **`heather show`** (`crates/cli/src/show.rs`):
  `show run:<last|-N|id-prefix>` renders a record in `human`, `short` or
  `json` (the record itself) from the events alone; `#d3` is one
  diagnostic, `#goals` every open goal, `#timings [--top N]` the slowest
  declarations of the run's table and those still running at a stop
  (`--timings` was a flag in §6.5; a flag name takes one kind of value
  everywhere, and `check --timings` takes a path). `show runs` lists the
  records with the reference that names each. A reference that names
  nothing is `error[cli/unknown-run]`. There is no `--full`: nothing in a
  diagnostic is elided yet (§6.2's term budget is not built), so every
  rendering is already full.
- **`--max-output <size>`** (`16KiB`, `4096`), also a `[defaults]` or
  profile key (`max-output`): whole diagnostics, in order, until the next
  would pass the budget; from there none, so the cut is a prefix. Verdicts
  and the end are always printed, then `note: 3 more diagnostics (2.1 KiB)
  not shown under --max-output; `heather show run:r-7f3a` prints them` (an
  `elided` event in JSON).
- **`@failed`**, a `check` target: the front door replaces it with the
  targets the last recorded `check` refused, and says the line it runs and
  the declarations the refusals were in on stderr
  (`error[cli/nothing-failed]` when there are none). It expands to targets,
  not to §4.2's declaration selection: `--only` replays the prefix from the
  module's previous image, and a module that failed stored none, so the
  note gives the `--cache --only …` line for a module that passed before.
- **Stops** (`crates/cli/src/rails.rs`), exit codes as §8.1: 3 for
  `error[rail/cpu]` and `error[rail/memory]`, 4 for `error[internal/panic]`
  (a panic that reached `main`), 130 for an interrupt. Each says the
  declaration begun last (`heather_elab::stats::running`, kept whether or
  not anything is collected), the limit and where it came from, and the
  `--limits` that would raise it; it is printed in the run's format and
  appended to its record, which it finishes. Under an address-space limit
  a thread that could not be spawned is the memory rail too.

**Deviation: no supervisor process (§8.2).** The report comes from inside
the run, which keeps its process id. The CPU limit's soft value is set two
CPU-seconds under its hard one (`limits::CPU_MARGIN`; equal below five
seconds), and `SIGXCPU` at the soft one is reported before the hard one's
`SIGKILL`. An abort while an address-space limit is set is the memory rail:
the standard library aborts on an allocation the limit refused, after
printing its size. Signal handlers write the signal to a pipe; a watcher
thread, started once the process has stopped re-executing and setting its
environment, writes the report straight to the file descriptors (no
stream lock another thread might hold), finishes the record and `_exit`s,
while an aborting thread waits in its handler. A supervisor would have
changed the process the tests and scripts signal and inspect:
`tests/limits.rs` reads `/proc/<child>/limits`, `tests/timings.rs` stops
`child.id()` with `SIGSTOP`, which a parent cannot pass on, and the test
runner signals the processes it starts. What the supervisor would have
added and this does not: a report after a `SIGKILL` (the hard limit, the
OOM killer), and a memory limit set before the process reserves anything
(`issues/limits-flag.md`). Limits set by a shell's `ulimit -t` have soft
equal to hard, so a run under them is still killed without a report.

Left: §6.2's term budget (and so `--full`), the `@failed` declaration
selection once a failed module's previous image can be found, the
`trace` events, and the rail report's `--> while` line with the
declaration's source position (the register keeps the name only).

### 11.1.5 Status of P4, the agent-facing half (2026-12-12)

Landed:

- **Targets** (§4.2; `crates/cli/src/targets.rs`), for `check` and
  `goals`. The front door reads each positional before the command does:
  a word that is a path stays one; `list` is the module the loader's
  resolution finds (`loader::find_module`) over the search the run will
  take; `list::List::len_append` is module `list`, declaration
  `List::len_append`, checked to exist (a misspelling gets the nearest; a
  name declared in another module names that module); `file.hthr:<line>` is
  the top-level declaration whose lines hold it; `@failed` as in P3;
  `@changed` is git's changed and untracked `.hthr` files. Declaration
  targets become `--only` plus their file, so they need the cache
  (`error[cli/target-needs-cache]`), must be in one file, and take no other
  target beside them; everything else is `error[cli/unknown-target]`. The
  line run is said on stderr (`targets: heather check --only …`), so a
  transcript shows what was checked. A declaration target over a store
  that never held its module is `error[check/only-no-image]` (before, an
  `elab/unclassified` `--only` refusal), whose page says to check the file
  once with `-P inner`; check-only-design §2 keeps that refusal rather than
  quietly checking the module whole.
- **`heather goals <target>…`**: `check` whose human and short output
  print each open goal (`?name`, a `decreasing` obligation) with its
  statement and the hypotheses in scope, and every other error on one line;
  warnings are not printed. Its JSON is `check`'s stream. `@failed` reads a
  `goals` run as it reads a `check`.
- **`check -e '<source>'`, `check -`** (§7.5) with `--import <module>`
  (repeatable, comma lists), also on `goals`. The source is written to a
  temporary directory as module `scratch_input`, removed when the run ends,
  and shown as `<-e>` or `<stdin>`. The imports are written ahead of the
  source on its first line, so every later line keeps its number and only
  line 1's columns count them. A lone `-` is a positional for every
  command. Beside another target, beside each other, with `--fix` or
  `--only`, or `--import` alone: `error[cli/source-conflict]`. Both run
  locally, never in the daemon. `@failed` after a run that refused only
  scratch source says there is no file to check again.
- **`heather help agents`** (§7.2): the loop, targets, output, the
  assurance line, exit codes and rails, then the profiles and `[x]` tasks
  of the workspace it runs in; about 60 lines.
- `show runs` and `show run:` print a recorded line with shell quoting,
  so it can be pasted back.

Deviation: §7.5 said nothing is published. With `--cache` the scratch
module's image is published like any module's; it is keyed by content, so
the same source replays, and no file names it. Without the cache (the
default) nothing is written. Not checking that at publish time kept the
image cache (`semantic.rs`) out of this round.

The rest of P4 is §11.1.6.

### 11.1.6 Status of P4, the rest (2026-12-12)

Landed:

- **The tree** (§3). `native {owned, x86, elf, reflect, warm, exports}`,
  `obj {lift, audit}`, `export {k0, web}` and `dev {probe, sat}` are
  groups; `spec::RENAMED` maps each old name to its path. The front door
  turns a new path back into the old name before `main` and the daemon see
  it (`spec::dispatch_name`), so neither changed. An old name runs as
  before and prints a `note:` naming the new path on stderr; `help <old>` is the new
  command's page; a typo of an old name is pointed at the new one. A group
  alone, or with a command it lacks, is `cli/unknown-command` naming its
  commands. `help --json` adds `renamed` (old → path) and `tasks`.
- **`heather build <file.hthr::fn | module::fn>`** and **`heather run …
  [-- args]`** are `native owned` (today's `compile-owned`) with
  `--emit elf,asm,report` (each optionally `=<path>`) and `-o`: `build`
  writes the executable unless told otherwise, `--emit report` implies it,
  and the default name is the function's. `run` takes the arguments after
  `--` as `--arg`s and writes nothing, so it has no `--emit` or `-o`
  (the refusal names `build`). A module name is found as an import would be. The
  native-owned line it runs is said on stderr (`build: heather native owned
  …`).
- **`heather fix <target>…`** is `check --fix`, plus **`--dry-run`**
  (print what would change, write nothing) and **`--diff`** (unified diffs
  of what was or would be written; `crates/cli/src/diff.rs`). Either one
  without `--fix` on `check` is `cli/flag-conflict`, pointing at `fix`. A
  `fix` with nothing to fix says so.
- **Targets for `fix`, `watch` and `obligations`.** `obligations` reads
  whole files, so a declaration target there is `cli/unknown-target` naming
  the file to give instead.
- **`heather x [<task> [args…]]`** (§9): the `[x]` table, listed when no
  task is named (and in `help agents` and `help --json`); an unknown task
  is `cli/unknown-task` with did-you-mean. The repository's table gains
  `perf`, `linked` and `closures`.
- **`check --plan`** (§7.6): loads the targets' modules, says how many the
  current image policy would replay and how many it would elaborate, what
  `-P cached`/`-P inner` would replay instead, and the last recorded check
  of the same files (not an `--only` run) with its wall and CPU time, which
  run records now keep (`end.json` `cpu_ms`); it warns when that CPU time
  is at or near the run's CPU rail. Nothing is elaborated.

Deviations and what is left:

- **`heather x` runs without the rails** and in the directory it was asked
  from, not the root: the tasks are scripts that set their own
  (`scripts/test` exports `HEATHER_LIMITS=off` for its children), and
  `scripts/issue` and the others read their arguments relative to where
  they are typed. The task's first word is made absolute when it is a file
  under the root. `x lint/docs` is not built in: `crates/cli/tests/cli_spec.rs`
  already holds the docs to the spec in every test lane.
- **§6.6 (human diagnostics to stdout) is deferred.** `--format short` and
  `--format json` already write the product to stdout and nothing else
  there; only human mode keeps diagnostics on stderr. Moving them breaks
  every fixture and script that reads human stderr, for no gain to an agent,
  which reads the short or JSON forms. It waits until something needs it.
- **A deprecated name prints its note on stderr in every format**, not as a
  JSON `notice` event (§11.3): the front door runs before the format is
  known, and stdout stays clean either way.
- The benchmark scripts (`scripts/bench-probes` and the like) keep the old
  names: `scripts/perf ab` runs them against older binaries, which know
  only those.
- Not done: §4.2's `@failed` as a declaration selection (it selects files),
  the hidden `__build-worker`, `show NAME`, and `search`/`ctx` (P5).

### 11.1.7 After the showcase: the critique's fixes (2026-12-12)

A showcase over a scratch workspace (a broken theorem, a lint, holes, a
module never cached), driven as an agent would drive it, found these; each
is fixed.

- **Diagnostics are scoped to the targets.** A run printed every warning of
  every imported module: `-P agent --review` on a one-theorem file printed
  188 standard-library warnings and, under the 16 KiB budget, cut the
  target's own error. Now an imported module's warnings are recorded
  (`"import":true`) and counted (`hidden_warnings` on the verdict and the
  end event), not printed; the human format says how many on one `note:`
  line. `--all-warnings` (on `check`, `fix`, `watch` and `show`) prints
  them. An imported module's *error* is still printed: it fails the target.
- **Errors come first under `--max-output`.** In the short and JSON formats
  with a budget, diagnostics are held until the verdict and released errors
  first, then warnings, each in run order, so a budget is spent on what
  fails the run. Without a budget, and in the human format, output stays
  streamed.
- **Summaries are a sentence.** The `summary` field and the short format
  print the message's first sentence (not after `e.g.`/`i.e.`, not inside
  backticks), at most 200 characters. A kernel rejection's summary is `the
  kernel rejected `x`: <why>`, where *why* is the elaborator's explanation
  or, without one, the kernel error in words (`codes::kernel_phrase`, one
  per `TypeError`). The full message reads `the kernel rejected `x`
  (NotConvertible): <why>`: the variant stays as a tag, which tests and
  `// expect-error(kernel)` directives match, and no longer stands as prose.
- **More messages have a code.** `cannot infer …` is `elab/cannot-infer`;
  unbound names in their other phrasings (`is not a declared global`, `is
  not reached from this module`, `has no field`, `is not a constructor of`)
  are `resolve/unbound`; a call with the wrong number of arguments is the
  new `elab/arity`.
- **A declaration target works on a module the store has never held.** It
  was `check/only-no-image`; now the module is checked whole (and its image
  stored), with a notice that says so, and the verdict is the whole check's
  (`ok (cache)`), not `ok (only)`. The next probe replays the rest. Plain
  `--only` keeps the refusal (`--only-fallback`, hidden, is the switch the
  target adds).
- **Stale-image notices are one line.** Under `-P inner` every replayed
  module printed a `cache:` notice (twenty in a standard-library run). They
  are recorded (`"cache":"stale"`) and counted, and the run prints one line;
  `heather show run:last#cache` lists them.
- **`@failed` reads the last check of files**, passing over a `-e` or stdin
  check, which no file holds.
- **Short warnings carry their id** (`(d4)`), as errors did, so `show
  run:last#d4` can fetch one.
- **`check -h` lists only what most runs need**: `--dry-run` and `--diff`
  belong to `fix` (hidden on `check`), `--plan` sits with the build flags.
- **The overview's native rows say which surface is which**: `native x86`
  is the legacy `runtime fn` compiler, `native owned` the compiler under
  `build` and `run` with all its options.
- **Records keep what was typed.** `cmd.json` gains `typed`, the command
  line before the front door expanded it (`-P agent`, a declaration target,
  `@failed`); `show runs`, a record's footer and `--plan`'s `last:` line
  print it. `argv` stays the line that ran.
- **`heather help --json <command>`** prints one command's spec (with the
  global flags), a few KiB against the whole interface's hundred.
- **A closed stdout ends the run quietly** (exit 141) instead of as
  `internal/panic`: `heather show run:last | head` is a normal thing to type.
- **The event stream has a schema**:
  `docs/infrastructure/check-events.schema.json` (JSON Schema 2020-12).
  `crates/cli/tests/events.rs` validates every event of a dozen runs, and
  of their records, against it, and refuses a schema keyword it does not
  check.

Seen and left: a declaration target in a module with a broken declaration
elsewhere can report that error too (the probe elaborated it rather than
replaying it), and the verdict reads `FAILED`. That is honest about the
file, but the verdict does not yet say that the target itself passed.
§11.1.8 closes it.

### 11.1.8 A declaration target's own verdict (2026-12-12)

A probe elaborates every declaration that does not replay, not only the
named ones: an edit after the target, or a declaration the stored image
holds nothing for, is elaborated beside it, and its errors fail the module.
So `heather check list::f` could read `FAILED` with `f` sound. The verdict
now says how each named declaration fared on its own:

```
lists.hthr: FAILED — 1 error, 1 warning; `lists::List::len_twice` itself checked; the module's errors are in other declarations
lists.hthr: FAILED — 1 error; `lists::List::len_nil_append` refused, `lists::List::len_twice` checked
```

- **Where it comes from.** `check_module_delta_only` returns the forced
  names it met on a refusal too (`OnlyRefused`), where it used to drop
  them; the session (`SemanticSession::judge_only`) gives each named
  declaration of a checked module a status. A declaration is `failed` when
  an error of its module is inside it (by span among the module's
  top-level items, else by the name a kernel refusal or an unsolved-goal
  listing carries) and `ok` when every error is inside another one.
  `not-checked` is a module no pass reached (an import failed first) or an
  error that points at no declaration; `not-found` a checked module that
  declares no such name. The whole-module fallback (§11.1.7) is judged the
  same way.
- **What prints.** The short format appends the note to a failed verdict
  line; the human format prints it on stderr under the error count; a
  passing verdict adds nothing (its `ok (only)` already says it). The JSON
  verdict carries `decls`, `[{"name", "status"}]`, on every verdict (empty
  without `--only`), in the schema.
- **What does not change.** The module's verdict and the exit code stay the
  module's: the errors were found and printed, and a run that printed an
  error and exited 0 would be read as clean by every script that reads
  only the code. An agent that asked about one declaration reads `decls`
  (or the note), not the exit code.

### 11.2 Testing

- The spec engine has unit tests, plus a **round-trip property**: for every
  command, render the spec's own examples, parse them, and compare.
- Each renderer gets golden files over shared fixtures (`crates/cli/tests`).
  The JSON schema has a checked-in JSON Schema document
  (`docs/infrastructure/check-events.schema.json`), and every event of the
  runs in `crates/cli/tests/events.rs`, and of their records, is validated
  against it.
- `explain` coverage: a test fails if a code is emitted with no page, and
  another if a page names a code that is never emitted.
- `lint/docs` runs in the PR lane.

### 11.3 Compatibility

- **Every current spelling remains accepted** as a hidden alias, for both
  commands and flags. Using one prints a single `note:` line on stderr in
  human mode, or a `notice` event in JSON mode, never on stdout. Scripts,
  tests and `scripts/test` children therefore keep working unchanged and
  migrate when convenient.
- Plain output stays byte for byte through P0 to P2. P1's codes appear only
  where today's output already has `error:` (`error:` becomes
  `error[code]:`). The fixtures that pin that text move in the same change.
- The stdout and stderr move (§6.6) is the one breaking change. It is gated
  behind `--format` until P4, then made the default with its own fixture
  update.

---

## 12. Non-goals

- **A package manager.** `.heather/config.toml` holds workspace settings.
  Packages belong to the modules design.
- **Interactive modes.** No TUI and no prompts. `watch` is the only
  long-running foreground command, and it streams events.
- **Changing what a verdict means.** No trust semantics move. The assurance
  record types what the ok line already says, and adds what it should have
  said (`-Z` options and switches set by the environment).
- **Network or telemetry of any kind.**
- **Renaming `scripts/*`.** `heather x` dispatches to them as they are.

## 13. Decisions (Minus, 2026-12-11)

1. **Codes are readable `family/name` names** (`conv/mismatch`), chosen for
   intuition and grepping (§6.2). Old names stay as permanent aliases when a
   code is renamed.
2. **Configuration lives in `.heather/config.toml`**, matching Cargo's
   `.cargo/config.toml` and leaving `heather.toml` free for packages (§5.1).
3. **`build` and `run` go to `owned fn`** (§3). `runtime fn` stays under
   `native x86`.
4. **A terminal does not change the format.** The content is the same
   everywhere; a terminal adds only colour and prettier glyphs to the human
   rendering (§6.4).
5. **The supervisor process is accepted** (§8.2).

## Related

- [ai-facing-tooling](../../issues/ai-facing-tooling.md): owns "every failure
  returns its search state as data". This document is its CLI and schema
  half.
- [limits-flag](../../issues/limits-flag.md): rails as a flag. §5.1 makes
  them a workspace default; §8.2 closes its "Left" items.
- [agent-skills-pack](../../issues/agent-skills-pack.md): the skills shrink
  to `explain`, `show run:` and `help agents`; §7.4 keeps them from going
  stale.
- [lemma-selection-and-search](../../issues/lemma-selection-and-search.md):
  owns `search` (§3).
- [check-only-design](check-only-design.md): the semantics of a declaration
  target (§4.2).
- [instrumentation-design](instrumentation-design.md): the timing tables a
  run record keeps (§6.5).
