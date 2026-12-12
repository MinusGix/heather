# cli: the command line

The command line itself was refused, before any file was read; the exit
code is 2. The refusal says what to write instead.

- `cli/unknown-command`: no such command (with the nearest one).
- `cli/unknown-flag`: the command has no such option (with the nearest
  one, or the commands that do have it).
- `cli/missing-value`: an option that takes a value was given none.
- `cli/unexpected-value`: a switch was given a value (`--cache=yes`).
- `cli/missing-argument`, `cli/unexpected-argument`: too few or too many
  arguments.
- `cli/unknown-code`: `heather explain` was given a code no page answers.
- `cli/unknown-profile`: `-P` names no profile (`heather help profiles`
  lists them), or a built-in one whose flags the command does not take
  (`-P cached` on `fmt`).
- `cli/unknown-switch`: `-Z` or `--trace` (or `HEATHER_TRACE`) names no
  switch or trace, or gives it a value it does not take
  (`heather help -Z`, `heather help --trace`).
- `cli/bad-config`: the workspace's `.heather/config.toml`, or
  `~/.heather/config.toml`, does not read. The refusal names the file and
  line: a key the file has no use for (with the nearest one), a value of
  the wrong kind, or a setting that would weaken a verdict, which belongs
  on the command line instead (`cache = true` → `--cache` or `-P cached`).
  `heather help config` shows what the file may say; every command is
  refused until it reads, as Cargo refuses a bad `.cargo/config.toml`.

- `cli/unknown-run`: `heather show` names no recorded run (`run:-9` past
  the oldest kept, an id no record has, two runs an id prefix both
  match), or nothing in one (`#d9` past its last diagnostic, `#timings`
  of a run that wrote no table). `heather show runs` lists the records.
- `cli/nothing-failed`: `heather check @failed` found no recorded `check`,
  or the last one refused nothing. Runs are recorded inside a workspace
  only, and not under `HEATHER_RUNS=off` or `[runs] keep = 0`.

- `cli/unknown-target`: a `check` or `goals` target names no file,
  directory, module or declaration: a misspelt module (with the nearest
  one), a declaration its module does not have (with the nearest, or the
  module that does declare it), or `file.hthr:<line>` on a line between
  declarations (with the nearest). Two declaration targets must be in one
  file, with no other target beside them.
- `cli/target-needs-cache`: a declaration target (`list::List::len_append`,
  `list.hthr:101`) replays the rest of its module from the store, so the
  line needs the cache: `-P inner`, `-P cached` or `--cache`.
- `cli/source-conflict`: `-e <source>` or `-` (stdin) was given beside
  another target, beside each other, or beside `--fix` or `--only`, which
  need a file; or `--import` was given without either.

`heather <command> --help` lists a command's options; `heather help --json`
gives the whole interface as data.
