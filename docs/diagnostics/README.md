# Diagnostic codes

Every diagnostic `heather` prints carries a code, a family and a name joined
by `/`: `conv/mismatch`, `resolve/unbound`, `tactic/omega`, `lint/nested-rewrite`.
The family says roughly what happened, so a script or an agent can branch on
it without reading the message; the human heading shows it
(`error[conv/mismatch]: …`), and `heather check --format json` puts it in each
`diagnostic` event's `code`.

`heather explain` lists every code; `heather explain <code>` prints its page:
the code's own page here (`<family>/<name>.md`) when it has one, otherwise its
family's (`<family>/README.md`). The pages are compiled into the binary, and
`crates/cli/tests/explain.rs` holds them to the codes the compiler emits.

Most elaboration errors are still free text that `crates/elab/src/codes.rs`
classifies by its opening words; what no rule recognises is
`elab/unclassified`. Classification never changes a message.

Design: `docs/infrastructure/cli-design.md` §6.2.
