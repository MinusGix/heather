---
title: native_owned: lex_tokens run OOMs in heather_run's thunk arena (1.5 GiB Vec growth)
status: closed
labels: [run,perf,tests]
created: 2026-12-06
updated: 2026-12-24
---

Seen 2026-12-06 on a branch over `origin/master` at 0b2260c whose diff is
proof-only `.hthr` modules nothing native imports (no Rust change):
`scripts/test -p heather-cli --test native_owned owned_nested_loops`
fails, twice in a row, in about 7 s.

`lex_tokens ["--report", "--run", "--arg", "str:ab 12+cd", "--arg", "zeros:6", …]`
dies with `memory allocation of 1610612736 bytes failed`, in
`heather_run`'s `alloc_thunk` (`crates/run/src/lib.rs:665`, a `Vec<State>`
growing past 1.5 GiB) under `delay` / `eval_loop`. The newest change there
is 9057eac (arena-allocated `Machine` handles with Cheney compaction).

The same lane's other native tests passed. Worth bisecting against 9057eac
and da3d9e8.

Also seen 2026-12-06 on clean `origin/master` (after the bytes-level
optimizer round 2 merge): `native_dropin`'s
`crc32_with_a_stack_table_links_behind_zlibs_signature` dies the same way
(`compile-owned examples/owned-native/crc.hthr crc32 --asm …`,
`memory allocation of 1073741824 bytes failed` under `--limits dev`), so
the arena growth is not specific to `lex_tokens`.

## Log

- 2026-12-24: Closed: this can't come up any more. It was a bug in the arena of the deleted interpreter crates/run. docs/native/compiler-design.md §2: owned programs run as compiled bytes. An evaluator for values is asked for again in issues/heather-eval.md
