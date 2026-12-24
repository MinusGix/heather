# Performance

`scripts/perf` measures how long Heather takes and writes a page about it,
`target/perf/index.html`. Use it for every question about speed.

```sh
scripts/perf --quick        # the standard library and the slopes
scripts/perf                # every part of the library as well
scripts/perf --record       # also add the main numbers to history.jsonl
scripts/perf compare        # what moved between the last two runs
scripts/perf ab master      # is this checkout faster than master?
scripts/perf diff           # which phases, modules and declarations moved since master?
scripts/perf why Nat::add_comm   # why is this declaration slow?
scripts/perf functions x86  # which Rust functions take the time?
scripts/perf functions --of Arena::walk   # who calls this one, and for what?
```

[2026-12-check-speed.md](2026-12-check-speed.md) says what made checking from an
empty cache cheaper in December 2026, what didn't, and what is largest now.
[Why checking the library costs what it does](../docs/infrastructure/structural-costs.md)
looks for the reasons behind that, with five proposals.

`scripts/perf ab` builds both and runs them in turns. Use it to judge a
change, since anything else the machine does then disturbs both alike.

## From the whole to one declaration

On the page, **Down to one declaration** goes from a part of the library to its
modules, to the declarations of one, to what was done for a declaration. It has
the trees of the slowest declarations, and `scripts/perf why` makes any other.
The address says what is open, so a view can be bookmarked. **Which functions**
does the same for the Rust code.

`scripts/perf diff` compares this checkout with a commit. Go by its
instructions and steps: the seconds of two runs of the same program can differ
by a tenth, and a declaration's steps hardly ever do.

## What is measured

- **Cold**: check a part of the library with an empty cache. For the standard
  library also on one core, which says how much work there is.
- **Warm**: check it again with nothing changed. This should take next to
  nothing.
- **Edits**: a comment in a file that nearly everything imports, a new
  declaration in a file that almost nothing imports, and a new theorem in the
  first. The page says how many modules the second one checked. If that grows,
  someone imports the file, so pick another (`LEAF` in `scripts/perf`).
- **Slopes**: programs of growing size, from `crates/k1-bench`. The page says
  what twice the size costs. About 2 is good. At 4 a program ten times as
  large takes a hundred times as long.
- **Commands** other than `check`.

The page shows where the time of a check goes, by phase, by module and by
declaration. `heather check --timings` prints the same for any file, and
`--profile FILE` writes it down in full. `crates/trace` collects it. A phase
counts without the phases inside it, so the parts add up.

## Why a declaration is slow

The page names the slowest declarations. `scripts/perf why NAME` takes one
apart. It checks the file of that declaration again, with its imports from a
cache, and prints

- **a tree of the work**: expressions with their line, tactic calls, searches
  and case splits of `ground`, and questions to the kernel. Each has its time,
  its own time without the parts inside, and the steps of the elaborator and of
  the kernel. Parts under 5% are left out, unless you say `--all`.
- **what was thrown away**: parts that failed, or that went well and were
  taken back.
- **what was asked again**: the elaborator lets the kernel evaluate large
  terms. This counts the questions about a term that it had asked about before.
- **the definitions that the kernel opened**, for those questions and for the
  final check. The steps of one run until the kernel opens the next. So they
  include what comes after it has returned.

Several threads share a large file. Each needs the statements, and one of them
the proof, which is the tree that is printed. The last lines say what the other
threads spent on the declaration, and why they stopped.

Watching takes time too, so trust the shares more than the seconds. The kernel's
steps are the same in every run. The elaborator's are for nearly all
declarations (`issues/declarations-restart-for-imports.md`).

`heather check FILE --watch NAME --profile OUT` writes the same as JSON. The
code reports parts with `heather_trace::span`. Add one where a tree ends in a
large part that doesn't say what it does.

## Seconds or instructions

Seconds are what people wait for. But they depend on the machine and on what
else it does. Instructions hardly do, so trust them when judging a change of
a few percent. Steps, which the slopes also count, never vary at all.

Compare seconds only on one machine. The history keeps the processor's name
with each line, and the page shows only lines of the same one.

## History

`history.jsonl` has one line for each recorded run. Record one after a change
that should show, and one before if the last is old. Whole runs stay in
`target/perf/runs/`, which is not committed.

The measurements and tools of the previous toolchain are in the tag
`legacy-final-2026-12`.
