---
title: Use Heather’s own lexer by default
reviewed: 2026-12-17
milestone: [self-lexer, nh-library]
needs: [shared-lowering]
---
## Done when
When you check a file on x86-64 Linux, Heather reads the source with its own lexer. A broken string still gets an error at the right character, and checking the library stays fast.

## Evidence
You can already opt in. Heather finds token boundaries and reads things like escapes in strings and numbers. Rust still finishes some tokens, including names and holes.

## Remaining
Finish those cases and the proof for how the parts of a number fit together. Compare both lexers on real files and on mistakes people make while typing.

## Resume
Start at `choose_lexer` in `crates/cli/src/main.rs`. Compare complete token streams, spans and diagnostics with `-Z lexer=linked` before changing the default. Time a whole check as well as scanning.

## Handoff
See [[self-lexer-linked]], [[heather-lexer-evaluated]], `crates/linked/tests/scanner.rs` and `crates/cli/tests/check.rs`. Check mantissa and shift composition. Preserve the bootstrap path.
