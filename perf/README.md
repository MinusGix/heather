# Performance

`scripts/perf` measures how long Heather takes and writes a page about it,
`target/perf/index.html`. Use it for every question about speed.

```sh
scripts/perf --quick        # the standard library and the slopes
scripts/perf                # every part of the library as well
scripts/perf --record       # also add the main numbers to history.jsonl
scripts/perf compare        # what moved between the last two runs
scripts/perf ab master      # is this checkout faster than master?
```

`scripts/perf ab` builds both and runs them in turns. Use it to judge a
change, since anything else the machine does then disturbs both alike.

## What is measured

- **Cold**: check a part of the library with an empty cache. For the standard
  library also on one core, which says how much work there is.
- **Warm**: check it again with nothing changed. This should take next to
  nothing.
- **Edits**: a comment in a file that nearly everything imports, a new
  declaration in a file that nothing imports, and a new theorem in the first.
- **Slopes**: programs of growing size, from `crates/k1-bench`. The page says
  what twice the size costs. About 2 is good. At 4 a program ten times as
  large takes a hundred times as long.
- **Commands** other than `check`.

The page shows where the time of a check goes, by phase, by module and by
declaration. `heather check --timings` prints the same for any file, and
`--profile FILE` writes it down in full. `crates/trace` collects it. A phase
counts without the phases inside it, so the parts add up.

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
