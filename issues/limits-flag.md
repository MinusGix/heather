---
title: Development resource limits as a `heather` flag, not a shell `ulimit`
status: open
labels: [tooling, cli]
area: infrastructure
created: 2026-11-15
updated: 2026-12-12
---

The rails that keep a development run from taking the whole machine
(CLAUDE.md: 8 GiB of address space, 120 CPU-s, no core) were a shell
`ulimit` written around every command. That put `ulimit` into commands meant
for users, who need none of it (Minus, 2026-11-15: "ulimits are primarily
for avoiding devtime being problematic … possibly we should include
something like that in the language itself, but as a flag, but it shouldn't
be in the command line").

## Built (2026-11-15)

`--limits <spec>` on every subcommand, and `HEATHER_LIMITS` in the
environment (`crates/cli/src/limits.rs`). Off unless asked for. `dev` is
the CLAUDE.md rail; `memory=<size>`, `cpu=<seconds>`, `core=<size>` and
`off` adjust it, read left to right (`dev,cpu=600`). The flag wins over the
environment. Each limit is set soft and hard by `setrlimit`, as `ulimit`
does, and only ever lowered: under the suite's 6 GiB rail, `dev` stays at
6 GiB.

The CLI crate's lint goes from `forbid` to `deny` for the one function
that calls `getrlimit`/`setrlimit`, as `crates/cache` and `crates/linked`
do for theirs.

Moved to it: CLAUDE.md's rail, `scripts/fmt`, `scripts/linked`'s
`compile-x86` runs, `scripts/sentinel`'s library check.

## Left

- Scripts that cap a `heather` child from Python with `preexec_fn`
  (`scripts/showcase`, `scripts/perf`, `scripts/bench-probes`,
  `scripts/probe-whnf-sharing`) still do; nothing a user types carries it.
  `scripts/showcase --heather` can point at an older binary, which would
  not know the flag.
- `scripts/test`, `scripts/bench*` and `run-test-targets.mjs` cap `cargo`
  and test binaries, which are not `heather`: those stay `ulimit`.
- Limits are set in `main`, after the process has started; a memory limit
  below what it reserves before `main` (about a gibibyte) crashes rather
  than refuses. Setting them before the allocator's first arena would take
  re-running the binary (as `one_malloc_arena` in PR #649 does for
  `MALLOC_ARENA_MAX`); the two could share that one `exec`.
- A rail kill still reads as `signal 9` (CPU) or an abort (memory) with no
  message. Saying which rail was met needs a `SIGXCPU` handler (a soft CPU
  limit under the hard one) or a check in the allocator.

## Log

- 2026-12-11: [[cli-frontend-redesign]] proposes the rails as a workspace default (heather.toml [defaults]) and a supervisor process that closes the two 'Left' items: limits set before the allocator's first arena, and a rail stop that names the rail and the declaration (docs/infrastructure/cli-design.md §5.1, §8.2).
- 2026-12-12: The rail is now a workspace default: the checkout's `.heather/config.toml` sets `[defaults] limits = "dev"`, which `--limits` and `HEATHER_LIMITS` beat; `daemon` and `watch` take only its core limit (the daemon bounds its own memory), a railed process's children inherit rather than re-apply it (`HEATHER_LIMITS_INHERITED`), and the limits are now set before `one_malloc_arena`'s re-execution (docs/infrastructure/cli-design.md §11.1.3). The supervisor (§8.2) is still to come.
- 2026-12-12: The CPU limit's soft value is now 2 CPU-s under its hard one (equal at 4 s and below), so a run reaching it gets SIGXCPU first and reports error[rail/cpu] with exit 3 and the running declaration (crates/cli/src/rails.rs) instead of dying silently; an abort under an address-space limit reports error[rail/memory]. A limit set before main still cannot be refused cleanly (the supervisor that would set it with prlimit was not built; cli-design §11.1.4).
