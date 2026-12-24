---
title: "`by grind` fails because of another theorem in the file"
status: closed
labels: [tactics, grind, bug]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
import std::num::nat;
fn zero(n: ℕ) → Bool { match n { 0 => true, _ + 1 => false } }
theorem a(n: ℕ, h: true = false): 0 < 0 { by grind }
theorem b(n: ℕ, h: zero(n) = false): 0 < 0 { by grind }
```

The error is at `a`:

    tactic kernel: Expected("constant pattern binding every parameter")

Without `b` in the file, `a` checks. `b` is false and has to fail, but with its own message and in its own place. In a longer file the
theorem beside it can be a true one, and `a` fails all the same. So one rule that can't be used ends the whole search, and the message
doesn't say which rule that was.

Where to start: `Elab::grind` in `crates/elab-v2-arena/src/tactics/grind.rs` collects the rules, and `Simp::register` in
`crates/k1-tactics/src/lib.rs` refuses one.

## Done when

A rule that can't be used is skipped, and `a` checks in this file.

## Log

- 2026-12-24: A rule that `grind` cannot use is left out. Tested in `crates/k1-cli/tests/products.rs`.
