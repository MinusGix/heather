---
title: Use the native compiler’s cycle-aware module loading in native warm
status: open
labels: [native,cli,modules]
area: infrastructure
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
---

At `12f46aa49`, discovery by [the native warmer](../crates/cli/src/native.rs)
stops at the existing `ordered_field` and `linarith` file cycle. Both
commands below reproduce it from the repository root with a release CLI.

```sh
target/release/heather native warm --limits dev --list examples/x86-native/word_mix.hthr
target/release/heather native warm --limits dev --list lib/lang/lexer/lexer_span.hthr
```

Both print `error: import cycle: ordered_field -> linarith -> ordered_field`.
This happens before checking certificates. The same cycle is reachable
without the scanner or any project-local imports. It also prevents the
[out-of-tree support discovery test](../crates/cli/tests/native.rs)
(`support_dir_flag_and_env_work_out_of_tree`) from checking its result.

`warm_closure` uses `loader::load_providing` and propagates any error.
The compilation path handles `load/import-cycle` with
`loader::load_extra_then_cyclic` and checks strongly connected components
with `load_cyclic_modules`. Use consistent cycle-aware loading for the
warm path, including when the caller provides a support library directory.

## Done when

- Both examples list the requested module and out-of-tree support discovery
  passes by flag and by environment variable.
- Verify `--unbuilt` and actual warming on a cold and a populated store.
  Define and test `--through` at a component boundary so a partial cycle is
  never checked as a complete module.
- Preserve rejection of invalid declaration cycles and missing modules.
