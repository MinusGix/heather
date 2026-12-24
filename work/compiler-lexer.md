---
title: Use Heather’s own lexer by default
reviewed: 2026-12-23
milestone: self-lexer
needs: [native-way-down]
---
## Done when
When you check a file on x86-64 Linux, Heather reads the source with its own lexer. A broken string still gets an error at the right character, and checking the library stays fast.

## Evidence
Heather has a lexer, a parser and part of an elaborator written in Heather, in `lib/k1`. For five library files they give exactly the same declarations as the Rust ones. They run inside the kernel, which is far too slow for daily use. The earlier lexer that ran as machine code belonged to the old compiler and is gone.

## Remaining
Run it natively, cover the rest of today's syntax, and compare both lexers on real files and on mistakes people make while typing.

## Resume
Compare `lib/k1/syntax/lexer.hthr` with `crates/syntax-v2` on all files of the library: which tokens are missing, and does an error point to the same place? `crates/k1-corpus/tests/k1_in_k1.rs` already compares five files and is the place to add more.

## Handoff
See the [plan](../docs/kernel/k1-self-hosting-plan.md), [[self-hosted-lexer]] and [[self-lexer-linked]]. The old scanner is `git show legacy-final-2026-12:lib/lang/lexer/lexer_scan.hthr`: one automaton with all states in one function, which is what the new compiler would like to read. A build from scratch must not need it.
