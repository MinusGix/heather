---
title: What the command line still lacks
status: open
labels: [tooling, cli, ai, design, diagnostics, lost-in-cutover]
area: infrastructure
created: 2026-12-11
updated: 2026-12-23
milestone: [none]
---

`heather` has a small, clear set of commands again: `new`, `init`, `check`, `watch`, `run`, `build`, `fmt`.
Projects have a cache, `--help` works everywhere, and a mistyped command gets a hint. The old one could do more.
`docs/infrastructure/cli-design.md` describes it. This issue lists what is missing and who owns it.

With an issue of its own:
- every error, not only the first: [[check-reports-every-error]]
- errors as JSON, codes and `explain`: [[json-diagnostics]]
- one declaration, `@failed`, `@changed`: [[check-one-declaration]]
- `-e` and standard input: [[check-a-snippet]]
- `eval`: [[heather-eval]]
- the axioms behind a theorem: [[axioms-behind-a-theorem]]
- expected refusals in a file: [[failing-blocks-in-language]]
- limits on memory and time: [[limits-flag]]
- how many threads: [[check-worker-threads]]
- a check that trusts no cache: [[heather-verify]]
- colour: [[diagnostic-source-syntax-highlighting]]
- small things such as `--root=lib`: [[command-line-small-gaps]]
- lints that repair a file, `fix`: [[lint-roadmap]]
- searching the library: [[lemma-search]]
- a counterexample to a statement: [[heather-disprove]]

Without one, to be done here if someone misses them:
- **A record of each run.** `heather show run:last` printed the last run again in full, so that a long
  output could be cut on the screen and nothing was lost. `show run:last#d3` was one error.
- **All goals of a file**, `heather goals`. Today `?goal` is an error, and only the first one is shown.
- **What an import is for**, `heather explain-import`: which names each import supplies, and whether it can go.
- **What can be shortened**, `heather probe`: it tried tactics on written proofs and
  replaced those that one step can do.
- `--format short`, one line for each error, and `--max-output`.
- `heather help --json`, so that a program can learn the options.

Decided by Minus on 2026-12-11 and still a good guide: a terminal changes only colours, never the
content, and whatever weakens an answer has to be written on the command line and shown in the answer.
What was left out on purpose with the project format is in §5 of
`docs/infrastructure/projects-and-packaging-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/cli-frontend-redesign.md`.
