---
title: Small things the command line refuses
status: open
labels: [cli, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Each was tried on 2026-12-24.

| You type | Today | Wanted |
| --- | --- | --- |
| `heather check --root=lib x.hthr` | `unknown option --root=lib` | the same as `--root lib` |
| `heather check --deny-axiom x.hthr` | `unknown option --deny-axiom` | "Did you mean `--deny-axioms`?", as for commands |
| `heather version` | `unknown command version` | the same as `--version` |
| `heather watch x.hthr` in a folder without a project | "this is not a Heather project" | watches that file and what it imports, as `check` checks it |
| `heather fmt src/` | prints all files one after another, without their names | an error that asks for `--write` or `--check` |
| `heather fmt --check src/` | names the files | also a count at the end |
| `heather new d1 --name foo` | `unknown option --name` | a project `foo` in the folder `d1` |
| `heather init sub` | "`heather init` takes nothing" | fine as it is, unless someone misses it |
| a mistyped option, a missing file, a wrong proof | exit status 1 for all three | 2 for a wrong command or a file that can't be read, so that a script can tell |

`heather watch` also clears the screen in any terminal. It should look at `TERM=dumb`, and ask for new files every 200 ms only if
nothing better is there.

The code is `crates/k1-cli/src/args.rs`, `watch.rs`, `lib.rs`, and `nearest` for the hints. The bigger gaps are in
[[cli-frontend-redesign]].

## Log

- 2026-12-24: `--profile` and `--wire-out` replace a source file if they get one: [[output-option-overwrites-a-source-file]].
