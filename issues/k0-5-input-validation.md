---
title: K0.5 accepts inputs its theorem excludes: declaration ids, Var bounds, .k0b modes, long input
status: open
labels: [kernel,k0,soundness,native]
area: kernel
milestone: [none]
created: 2026-12-16
updated: 2026-12-16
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

## Done when

- The binary rejects a declaration id that is not below the node count and a
  `Var` index that is not below the bound, with the proofs deriving those
  facts in place of assuming them.
- The `.k0b` modes are gone from the shipped binary or cannot exit 0.
- Input that fills the buffer is an error.

## What it assumes from elsewhere

- [[k0-5-start-theorem-vacuous-hdom]] owns the statement of the start
  theorem. Assumed here: only that the bounds stay explicit hypotheses until
  the checks exist.
