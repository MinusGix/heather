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

`heather <command> --help` lists a command's options; `heather help --json`
gives the whole interface as data.
