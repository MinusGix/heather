# Command-line reference

> **Previous toolchain.** This page describes Heather before the K1 cutover
> (tag `legacy-final-2026-12`). Many forms, tactics and commands here do not
> work in the current checker. Run `heather --help`, or read the
> [CLI guide](../../../crates/k1-cli/README.md), for the current commands.

## Check

```text
heather check [options] <target>...
heather goals [options] <target>...
```

A directory checks its `.hthr` files as one deduplicated import closure.
`goals` is `check` printing each open goal with the hypotheses in scope,
and every other error on one line. Important options:

| Option | Meaning |
|---|---|
| `-L <dir>` | Add a module search directory; repeatable |
| `--cache` | Read and write accepted declaration cache entries |
| `--cache-dir <dir>` | Select the cache directory and enable caching |
| `--accept-stale-images` | Kernel-recheck semantic images from another compiler build |
| `--only a,b` | With cache, elaborate and gate only named declarations |
| `--allow-axioms` | Allow files that declare or emit axioms (axioms are refused by default) |
| `--review` | Enable additional review-mode lints |
| `--timings <file.tsv>` | Write per-declaration and run attribution |
| `--kernel-workers <n>` | Set proof-checking worker count |
| `--format human\|short\|json` | How the run is printed; `--json` is `--format json` |
| `--max-output <size>` | Print at most this much of the diagnostics (`16KiB`); the record keeps all |
| `-P <profile>` | A named bundle of flags (below) |

A target is one of:

| Target | Means |
|---|---|
| `file.hthr`, `dir/` | The file with its imports; the directory's files |
| `list` | A module, by the name `import` finds it by |
| `list::List::len_append` | One declaration over its module's stored image (needs the cache: `-P inner`) |
| `list.hthr:101` | The declaration around that line, the same way |
| `@failed` | The files the last recorded `check` refused |
| `@changed` | The `.hthr` files git sees changed or untracked |
| `-` | Source read from stdin, shown as `<stdin>` |

`-e '<source>'` checks text as a module of its own, shown as `<-e>`, and
`--import <module>` (repeatable) gives it, or stdin's source, its imports:

```text
heather check -e 'theorem t(): Cons(1, Nil<Nat>).len() = 1 { refl }' --import list
```

The imports are written ahead of the source on its first line, so later
lines keep their numbers. The front door says what a target was read as
(`targets: heather check --only List::len_append lib/std/data/list.hthr`).
A declaration target on a cache that has never seen its module is
`error[check/only-no-image]`: check the file once with `-P inner`.

Exit status is 0 for success, 1 for source diagnostics, 2 for invocation
or loading failures, 3 for a run stopped at a resource limit
(`error[rail/cpu]`, `error[rail/memory]`), 4 for an internal error
(`error[internal/panic]`), and 130 for an interrupt. Every diagnostic
carries a code such as `error[conv/mismatch]`, and
`heather explain conv/mismatch` says what it means and what usually fixes
it.

## Run records

Inside a workspace every `check` keeps what it reported under
`target/heather/runs/`, so a fact computed once is fetched rather than
computed again:

```text
heather show run:last              # the last run, every diagnostic in full
heather show run:last#d3           # one diagnostic (a short line ends with its id)
heather show run:last#goals        # every open goal
heather show run:-2 --format json  # the run before, as its event stream
heather show runs                  # the records kept
```

The newest 20 are kept; `[runs] keep = <n>` in the workspace file changes
that, and `HEATHER_RUNS=off` records nothing.

`heather help agents` is the same, shortened for scripts and agents: the
loop (check, show a diagnostic, goals, explain, `@failed`), the output
formats and exit codes, and the profiles and tasks of the workspace it runs
in.

## Profiles

`-P <name>` stands for flags, written where it stands, so a flag after it
still wins:

| Profile | Flags |
|---|---|
| `exact` | none: the default, and what a final check runs |
| `cached` | `--cache` |
| `inner` | `--cache --accept-stale-images` |

A workspace may add profiles of its own that set presentation and
resources (`format`, `max-output`, `kernel-workers`); `heather help profiles` lists the
ones in effect.

## Workspace configuration

`heather` reads the nearest `.heather/config.toml` above the directory it
runs in. Outside one it behaves as it always has.

```toml
[paths]
search = ["lib/std", "lib"]   # the default search path, from the workspace root

[defaults]
kernel-workers = 4
format = "short"

[profile.agent]
format = "json"
```

Nothing in the file can weaken a verdict: the cache, stale images and the
`-Z` switches are given on the command line. A key the file does not know
is refused with its line. `heather env` prints every setting a run in this
directory would take and where each comes from; `heather help config` has
the details.

## Switches and traces

`-Z <name>=<value>` selects what a run means, such as which lexer cuts the
tokens (`-Z lexer=linked`); a run under one says so beside its verdict.
`--trace <name>,...` prints what a part of the run does, on stderr, and
never changes a verdict. `heather help -Z` and `heather help --trace` list
them.

## Inspect obligations and axioms

```text
heather obligations [check options] [--json] <file.hthr>...
heather axioms <target> [check options] [--json] <file-or-directory>...
```

`obligations` reports representation/implementation obligations.
`axioms` reports the explicit axiom provenance of a target declaration.

## Format

```text
heather fmt [--check] <file-or-directory>...
```

`--check` reports non-canonical files without rewriting them.

## Fix

```text
heather fix [options] <target>...
```

`fix` is `check --fix`: when the check passes, it applies the suggestions
that come with a machine-applicable fix (`--review` adds the review lints'
ones), then checks the changed files again. `--dry-run` prints what it
would change and writes nothing, and `--diff` prints each change as a
unified diff:

```text
heather fix --review --dry-run --diff @changed
```

## Plan a check

```text
heather check --plan [options] <target>...
```

`--plan` elaborates nothing. It says how many of the targets' modules the
image policy would replay and how many it would elaborate, what
`-P cached` and `-P inner` would replay instead, how long the last recorded
check of the same files took, and the CPU limit this run would take.

## Build and run an `owned fn`

```text
heather build <file.hthr::function> [--emit elf,asm,report] [-o <out>] [options]
heather run <file.hthr::function> [options] [-- <u64>...]
```

`build` writes the function as an x86-64 executable, named after the
function unless `-o` names it. `--emit` chooses what to write: `elf`, `asm`
(the assembly, `<out>.s`) and `report`; each takes its own path as
`asm=gcd.s`. `run` builds it in memory and runs it with the arguments after
`--`, so `heather run examples/owned-native/arith.hthr::gcd -- 12 18`
prints `ran: exit status 6`. A module name works in place of the file
(`arith::gcd`, with `-L examples/owned-native`). Both are
`heather native owned`, which keeps the full option list.

## Native and object code

```text
heather native owned <file.hthr> <function> [options]
heather native x86 <file.hthr> <function> -o <output.s> [options]
heather native elf <file.hthr> [<program>] -o <executable> [options]
heather obj lift <file.o> <symbol> [options]
heather obj audit <file.o-or-directory>... [options]
heather export k0 <path>...
heather export web <path>... -o <directory>
heather dev probe [options] <file-or-dir>...
heather dev sat <file.cnf>
```

`native x86` exports a supported `runtime fn` through the certified x86
pipeline; see `examples/x86-native/README.md` for the supported source
subset, callee options and proof boundary. The earlier names
(`compile-owned`, `compile-x86`, `write-elf`, `lift-obj`, `export-k0`, …)
keep working and print their new name on stderr.

## Repository tasks

```text
heather x [<task> [<argument>...]]
```

Inside a workspace, `heather x` lists the tasks its
`.heather/config.toml` declares under `[x]`, and `heather x <task>` runs
one with the arguments that follow; in this repository `heather x test
--fast` is `scripts/test --fast`.

## Build this book

With `mdbook` installed:

```console
$ mdbook build
$ mdbook serve --open
```

The generated site is written to `target/book`.
