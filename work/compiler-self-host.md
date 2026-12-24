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
Ask the new compiler what it would need: go through the functions of `lib/k1/kernel/check.hthr` with `by read` and sort the refusals. Trees in memory and calls will lead the list. That is an order of work for the parts B, D and E, with a real program behind it.

## Handoff
See the [plan with three rungs](../docs/kernel/k1-self-hosting-plan.md), part H of the [design](../docs/native/compiler-design.md) and [[self-hosted-compiler]]. The plan still names the route through C, which [goes away](../issues/no-c-in-the-build.md). Keep the certificate checker independent of the compiler it checks.
