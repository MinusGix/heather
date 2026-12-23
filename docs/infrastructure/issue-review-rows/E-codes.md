Each message of the old checker had a code such as `conv/mismatch`, `resolve/unbound`
or `tactic/omega`, and `heather explain conv/mismatch` printed a page about it: usual causes, and
what to do. `heather check --format json` put the code in each message, so that a
script or an agent could act on it.

Today there are no codes and there is no `explain`. `heather check --json` prints an error as
plain text, the same as without `--json`.

The pages are still in `docs/diagnostics`, and nothing prints them. They speak of
`refl`, `rewrite` and `heather check --review`. The code is
`git show legacy-final-2026-12:crates/elab/src/codes.rs` and
`git show legacy-final-2026-12:crates/cli/src/explain.rs`.

Decided by Minus on 2026-12-11: a code is `family/name`, in small letters with dashes, for
reading and searching. Not a number.

What the old one taught: most codes were guessed from the first words of the message. A
code that is given where the error is made is better, and in the new elaborator most
errors are plain strings (`Err("no instance".into())`), so this goes together with
[[messages-that-dont-say-what-is-wrong]].

## Done when

- `heather check --json` prints one JSON object for each error: code, file, line, column, message,
  and the goal with its hypotheses if there is one.
- `heather explain <code>` prints a page with a mistake and its repair in today's syntax.
- The pages in `docs/diagnostics` are about codes that exist, and the others are gone. A test holds the two together.
