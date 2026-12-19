---
title: Have Heather compile part of its own compiler
reviewed: 2026-12-17
milestone: [self-compiler, hih-passes]
---
## Done when
You can build a native program with a compiler stage that Heather compiled itself. The kernel still checks the result, and a clean checkout can repeat the build.

## Evidence
Heather already describes how to turn a program into machine code. The original plan was to compile that code generator and use it to write executables. The build has changed since then.

## Remaining
Pick a stage the compiler uses every day, run its compiled version on a real build and show exactly what Rust still has to do.

## Resume
Trace one current executable build from the CLI to emitted bytes. Find a Heather stage on that path, run it natively beside the existing route, then use its output to build the same example again.

## Handoff
See [[self-hosted-compiler]], `lib/native/native_compile.hthr` and Horizon 3 in `docs/kernel/trust-and-bootstrap-status.md`. Recheck where the old `write-elf` proposal fits the current compiler. Keep the certificate checker independent.
