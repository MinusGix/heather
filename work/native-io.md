---
title: Prove what a compiled command actually reads and writes
reviewed: 2026-12-17
milestone: [nh-effects, hih-program-logic]
---
## Done when
For a program like cat, Heather can prove which bytes reach the output and what exit status you get, even if the system accepts only part of a write or the disk fills up.

## Evidence
The compiled filters already copy and count real input. Tests include a device that refuses writes. The proof about the machine code doesn’t yet connect those effects to what the source says.

## Remaining
Follow the program from the first read through the last write or error. Try the same proof on a second filter to see what carries over.

## Resume
Trace `cat` in `examples/owned-native/filters.hthr` through `lib/lang/ownership/run.hthr`. Replace the pure treatment of `Going(m.io)` for this proof with an explicit I/O trace. Exercise short writes, EOF and failure.

## Handoff
See [[owned-io-level2-world]] and §6 of `docs/native/owned-native-cli.md`. Compare the existing interaction tree semantics with the syscall contract before adding a new model.
