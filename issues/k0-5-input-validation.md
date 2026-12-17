---
title: K0.5 accepts inputs its theorem excludes: declaration ids, Var bounds, .k0b modes, long input
status: open
labels: [kernel,k0,soundness,native]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-17
---

Found by the 2026-12-16 trust audit (`docs/kernel/trust-audit-2026-12.md`, finding 4).

## Problem

The K0.5 binary accepts inputs that its theorem's hypotheses exclude, and the
exclusion is left to whoever runs it.

- **Declaration ids.** `parse_decl_line` (`lib/c0/k0_5_parse.hthr`) stores
  `ty_id` and `body_id` without comparing them with the node count. The first
  use, `check_deps_hbody` (`lib/c0/k0_5_check.hthr`), compares the id with
  `ctx[1]`, the current arena length, which after the first declaration
  includes nodes the checker allocated while checking. `check_env_one_decl_h`
  then resets `ctx[1]` to the initial length and checks the term. A
  certificate can therefore name a scratch node as a type or body. Whether
  that reaches an accepted false statement is not established; it needs an
  adversarial test and then a fix.
- **`Var` indices.** The proofs assume every `Var` index is below `2^50`
  (`K0ArenaVarBounded`). The arena validator computes `loose = index + 1`.
- **Input not starting with `k0 1`.** `_start` treats it as a `.k0b` image and
  dispatches on a mode word in its header: mode 1 validates the arena and
  exits 0, mode 2 prints a weak head normal form and exits 0, modes 0 and 3
  take `allow_axioms` from the mode. Exit status 0 is a strict check only for
  text input.
- **Long input.** At 128 MiB the read loop stops and the truncated buffer is
  parsed.
- **Nothing to check.** Empty input, a header alone, and nodes with no
  declaration all exit 0 with a summary of zeros. `k0_check` and `k0_lean`
  call each malformed.
- **Names.** Two declarations may share a name; names are not compared.
- **Lines of carriage returns.** A line holding only `\r\r` is skipped.

## Done when

- The binary rejects a declaration id that is not below the node count and a
  `Var` index that is not below the bound, with the proofs deriving those
  facts in place of assuming them.
- The `.k0b` modes are gone from the shipped binary or cannot exit 0.
- Input that fills the buffer is an error.
- A run that verified no declaration cannot exit 0.
- `K05_ACCEPTS_MALFORMED` in `crates/cli/tests/k0_5_elf.rs` is empty: K0.5
  refuses every corpus file the other two checkers call malformed.

## What it assumes from elsewhere

- [[k0-5-start-theorem-vacuous-hdom]] owns the statement of the start
  theorem. Assumed here: only that the bounds stay explicit hypotheses until
  the checks exist.

## Log

- 2026-12-17: Ran the emitted executable on the `.k0` conformance corpus beside `k0_check`
  and `k0_lean` (`crates/cli/tests/k0_5_elf.rs`; `MANIFEST.tsv` has a column for
  it). It agrees on every accepted and every rejected certificate, verdict count
  for verdict count, and refuses 39 of the 45 malformed files. The six it
  accepts are listed in the test and in the corpus README: empty input, a
  certificate with no declaration (two files), a repeated name, a line of
  carriage returns, and a variable index of 2^32 on a node nothing refers to.
  The first three exit 0 having checked nothing, which is the one that matters
  to anyone reading the exit status. Added those to the problem list and to
  "done when".

  `k0_check` and `k0_lean` now require the file to begin with the bytes `k0 1`,
  as `_start` does before it takes the text path, so the three no longer differ
  on the header.
- 2026-12-17: `scripts/k0-5-check <k0_5> <file.k0>` runs the executable and vouches only for
  text input that declares something, no name twice, whose summary accounts for
  every declaration. It refuses four of the six corpus files K0.5 accepts
  (empty input, no declarations twice over, a repeated name); the two it still
  lets through are the carriage-return line and the unused 2^32 index, where
  every declaration is checked all the same. It is a shell script and proves
  nothing: the fix remains in the program. `crates/cli/tests/k0_5_elf.rs` holds
  the script to the corpus.
