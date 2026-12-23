---
title: Have Heather compile part of its own compiler
reviewed: 2026-12-23
milestone: [self-compiler, nc-itself]
---
## Done when
You can build a native program with a compiler stage that Heather compiled itself. The kernel still checks the result, and a clean checkout can repeat the build.

## Evidence
Two things exist. `lib/k1` is Heather's front end and checker in Heather, and gives the same result as the Rust one on five library files. `lib/native/machine` turns a function into proved bytes, itself written in Heather and run by the kernel.

## Remaining
Run either of them natively. The front end still needs explicit self-calls, nested patterns, operators, codata, many files at once and good messages. The native compiler needs calls, trees in memory and object files before it can compile itself.

## Resume
Take the shorter road first: compile `lib/k1/kernel/check.hthr` through C with `heather build`, and run it on a declaration file written by `heather wire`. `crates/k1-corpus/tests/selfcheck.rs` does this for part of it. Note what the C route refuses.

## Handoff
See the [plan with three rungs](../docs/kernel/k1-self-hosting-plan.md), part H of the [design](../docs/native/compiler-design.md) and [[self-hosted-compiler]]. Keep the certificate checker independent of the compiler it checks.
