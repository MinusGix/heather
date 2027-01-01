---
title: Four Clippy warnings in native ELF checks and arena conversion
status: open
labels: [tooling,k1,testing]
area: infrastructure
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

A clean checkout of `origin/master` at `1ab363b1e600165c73351bb27f336e1a42542938`
fails `scripts/test --lints` with Rust 1.100.1. The same four warnings occur
when testing the file channel compiler. They affect the exit status of the
full run even if the tests pass.

* `crates/k1-arena/src/calls.rs:70` reports `collapsible_match` in the
  `ElimNat` congruence case. Review the match guard with the kernel owner.
* `crates/k1-cli/src/inspect/elf.rs:512,525,551` report
  `manual_is_multiple_of` for the size checks on `SHT_GROUP`,
  `SHT_SYMTAB_SHNDX` and `PT_DYNAMIC`.

## Done when

`scripts/test --lints` passes with warnings denied and the arena conversion
and ELF inspection tests still pass.
