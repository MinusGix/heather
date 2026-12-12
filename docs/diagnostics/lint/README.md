# lint: warnings

`lint/<name>` is a warning from the lint `<name>`. A warning never fails a
check and never changes its `ok` line. Some lints offer a mechanical fix,
which `heather check --fix` applies to the files named on the command line
and then re-checks; review-only lints run under `heather check --review`.

The lints and what each looks for are declared in
`crates/elab/src/lint.rs`; the warning's message says what to write instead.
Design: `docs/elaborator/diagnostic-warnings-design.md`.
