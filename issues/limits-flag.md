---
title: Say it when a check runs out of time or memory
status: open
labels: [tooling, cli, lost-in-cutover]
area: infrastructure
created: 2026-11-15
updated: 2026-12-24
milestone: [none]
---

`heather` has no limits of its own. In the repository `scripts/capped` sets them from outside, and then a
check ends like this:

```text
$ CPU_SECONDS=2 scripts/capped target/release/heather check --timings --profile p.json …
Killed                        (exit 137, no timings printed, no p.json written)
$ MEMORY_GIB=1 scripts/capped target/release/heather check …
thread '<unnamed>' panicked at crates/k1/src/nesting.rs:40:10:
a thread for deep terms: Os { code: 11, kind: WouldBlock, … }
```

Neither says that a limit was reached, or which declaration was being checked. That name is
the one thing you need. The old command had `--limits dev,cpu=600` and a variable for it, stopped with
`error[rail/cpu]` or `error[rail/memory]` and the running declaration, and `--timings` had written its
rows up to there.

## Wanted

- An option or a setting for time and memory. Off for users unless they ask: Minus said on 2026-11-15 that the limits
  are for development and shouldn't be in commands that users type.
- At a limit, a message with its name, its size and the declaration, and an exit status of its own.
- `--timings` and `--profile` write what they have when the run is stopped.
- Too little memory for the first thread is an error message, not a panic.
- For each declaration the timings also say by how much the memory grew. The old table had that, and it's what finds the one that eats the machine.
- `scripts/capped` can then go. The file `.heather/config.toml`, where the old command found its limits, was deleted on
  2026-12-23 because nothing read it. A setting could go into `heather.toml` instead.

How it was done: a soft CPU limit two seconds under the hard one, so that SIGXCPU arrives first
and a handler can speak (`git show legacy-final-2026-12:crates/cli/src/rails.rs`), and a message when an
allocation fails under a limit on addresses. That limit counts reserved addresses, not used memory,
so a process can fail far below it: threads and allocators reserve more than they use.

## Done when

A proof that never ends, checked with a limit of 5 seconds, gives an error that names it.

The text before the move to K1: `git show legacy-final-2026-12:issues/limits-flag.md`.

## From merged issues

- [[timings-killed-run-test-races-stop]]: Write the table so that a reader never sees it half replaced: append only, or write a new file and rename it. The old one lost a row when it was killed while rewriting.
- [[worker-rail-virtual-address-headroom]]: Seen once with eight threads under 6 GiB: an allocation of 144 bytes failed at about 2 GB in use. Suspects are 8 MiB of stack per thread and the 64 MiB that glibc reserves per thread, which MALLOC_ARENA_MAX=2 would show.
- [[ownership-join-chain-cost]]: `let a1 = if a0 < 5 { a0 + 1 } else { a0 + 3 }; let a2 = if a1 < 6 { a1 + 1 } else { a1 + 3 }; …` checks with 12 such lines. The 13th gives "elaboration exceeded its limit (fuel)". The value of each line is written into the next one, so the work doubles. The compiler and proofs meet this in ordinary code.
- [[runtime-generator-large-function-limits]]: A chain of 110 `else if x == k { … }` is refused with "expected shallower nesting", and 60 are accepted. The old compiler had its own limit near 100. A long `else if` isn't nested for the person who writes it.
