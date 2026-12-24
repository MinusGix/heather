---
title: Errors that a program can read
status: open
labels: [diagnostics, cli, tooling, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

`heather check --json` prints one line of numbers when all is well. When something is wrong it
prints nothing for a program, only the text for people on standard error:

```text
main.hthr:1:20: error: `Refl()` proves an equality only when both sides compute to the same value
```

The old command wrote one JSON line for each error, with the file, the range, the message, the
notes, the goals and a code such as `conv/mismatch`, `resolve/unbound` or `tactic/omega`. `heather explain
conv/mismatch` printed a page about it. The 25 pages are still in
`docs/diagnostics/`, but nothing prints those codes any more.

Agents write most of the Heather there is. A code lets them tell "this name doesn't exist"
from "omega found a counterexample" without guessing from words that may change.

## Wanted

- `--json` writes an object for each error and warning and one at the end, with a version number.
  `docs/infrastructure/check-events.schema.json` describes the old ones.
- Each error has a code where it is made, not found again from its first words as before.
  The words stay as they are. An error without a code says so.
- `heather explain <code>` prints the page, and a test holds pages and codes to each other.
- Goals and hypotheses are fields of their own, as an editor needs them
  ([[lsp-from-the-meta-layer]]).

Minus decided on 2026-12-11 that codes are readable names, `family/name`, and that a terminal
changes only colours, never the content. The design is in
`docs/infrastructure/cli-design.md` §6. What an error should say is [[ai-facing-tooling]].

## From the audit of 2026-12-24

- Where the old codes were given and printed: `git show legacy-final-2026-12:crates/elab/src/codes.rs` and `git show legacy-final-2026-12:crates/cli/src/explain.rs`.

## Done when

A script can list the code and place of every error of a check without reading the message.
