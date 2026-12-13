---
title: CLI front-door tests failed under the PR lane's root cwd and suite daemon
status: closed
labels: [testing]
area: infrastructure
created: 2026-12-12
updated: 2026-12-13
---

Two tests that came with the declarative CLI arguments (`crates/cli/src/args/`) failed in a full `scripts/test --pr` run and pass when run alone (`scripts/test -p heather-cli --lib build_and_run_are_compile_owned`, `scripts/test -p heather-cli --test check a_json_run_is_a_stream`):

- `args::tests::build_and_run_are_compile_owned_with_emit_spelled_out` (crates/cli/src/args/tests.rs): `build tests/fixtures/good.hthr::double` answered `cli/unknown-target`, "no file `tests/fixtures/good.hthr`". The path resolves against the process's current directory (`front_door` reads `std::env::current_dir()`), so it depends on where and alongside what the test binary runs.
- `a_json_run_is_a_stream_of_events_ending_in_its_exit_code` (crates/cli/tests/check.rs:1073): the end event said `"served_by":"daemon"` where the test expects `"process"`; a daemon another test (or a developer's run) left on the shared socket served the run.

Wanted: both tests independent of the process's directory and of daemons other tests start: an explicit cwd or absolute fixture path, and `--no-daemon` (or a private socket) where the test asserts who served the run.

## Log

- 2026-12-13: Not flaky: deterministic in the lane. `scripts/run-test-targets.mjs` runs the test binaries from the repository's root (a focused `scripts/test -p …` run from the crate's directory), so `tests/fixtures/good.hthr` was not found; and the lane starts a suite daemon and exports `HEATHER_DAEMON_SOCKET`, which served the JSON run. The lane selected them because this branch touched `crates/cli/src/args/spec.rs`. Fixed: the args test names its fixtures by `CARGO_MANIFEST_DIR` and expects a found module spelled from whatever the current directory is; the JSON test removes `HEATHER_DAEMON_SOCKET` and sets `HEATHER_NO_DAEMON=1`, as `crates/cli/tests/events.rs` does.
