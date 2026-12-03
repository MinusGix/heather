---
title: owned fn: nth(i).unwrap_or(d) compiles to an unchecked read
status: closed
labels: [ownership,native,soundness]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

`xs.nth(i).unwrap_or(0)` is total in the source: past the list it answers 0.
The `owned fn` reflector reads it as an element read, which the checker
answers with an `Inside` residual (the read owes `i < xs.len()`), and
placement lowers it to a plain load. So the program `compile-owned` writes
is the source's only where every such read is in bounds: that is the
level-2 precondition (`pres`) the composed `EndToEnd` is stated under, and
nothing in the ELF prelude or the `.s` shim checks it.

Found running `examples/owned-native/kernels.hthr`'s `sum_words`: with
`--arg 1,2 --arg 100000` the source answers 3 and the ELF faults reading
past its data segment.

Either the reflector reads `nth(i).unwrap_or(d)` as a guarded read (a
`Join` on `i < len`, the default in the other arm, which places as a
compare and a load), so the native code is total as the source is; or the
surface keeps an unchecked index form and `nth(...).unwrap_or(...)` stays
total. Until then docs/native/owned-native-cli.md §4 states the
precondition.

## Done when

A compiled `owned fn` answers as its source does for an index past a
list it reads, or the surface spelling that compiles to an unchecked read
is a distinct one whose bound the caller states.

## Log

- 2026-12-03: Fixed. The reflector (`lib/lang/ownership/owned.hthr`) reads
  `xs.nth(i).unwrap_or(d)` as a guarded read: a `Len`, then a `Join` on
  `i < len` whose yes arm reads and whose no arm yields the default. It
  reads `xs[i] := v` and `xs.update(i, f)` as a guarded write, which leaves
  the list as it was past its end. A test the program already makes,
  `if i < xs.len()` (or `i.toNat() < xs.len()`), is a known fact in its yes
  arm, so a read or write under it stays a plain one. The proven read
  `xs.at(i)` (`List::at(i, h: i < xs.len() := infer)`) reflects to a plain
  `Read`. `sum_words` with `--arg 1,2 --arg 100000` now gives an ELF that
  exits 3, with a kernel-checked certificate
  (`crates/cli/tests/native_owned.rs`). The reads are pinned by shape and by
  bytes-level runs past the end in
  `lib/_tests/lang/ownership/indexing_tests.hthr`. Cost: `axpy`'s loop now
  keeps its three length words and takes nine
  (issues/owned-loop-nine-words-guarded-reads.md).
