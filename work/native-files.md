---
title: Pass a filename to a native Heather command
reviewed: 2026-12-17
milestone: nh-effects
---
## Done when
You can run a Heather version of wc -c on a named file, pipe the same bytes into it and get the same count. A missing file gives a useful error and a failing exit status.

## Evidence
The byte counter already works on standard input. An owned function still has no ordinary way to read the command line arguments it started with.

## Remaining
Get the filename into the program, open and close the file, and handle bad arguments and read errors. Keep the counting code shared with the pipe version.

## Resume
Trace process entry to the owned function in `examples/owned-native/filters.hthr`. Check what the syscall layer already exposes for opening files. Test a path containing spaces and an empty file.

## Handoff
See [[owned-io-argv]] and `docs/native/owned-native-cli.md`. Record the ownership and lifetime of argument bytes and who closes the descriptor on each exit.
