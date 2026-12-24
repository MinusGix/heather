---
title: A declaration with tactics is elaborated until the first one, then again from the start
status: open
labels: [elaborator,performance]
area: elaborator
created: 2026-12-23
updated: 2026-12-23
---

`Module::items` elaborates every declaration without the tactics' environment at first. The first tactic then fails
with "tactic needs a synchronized kernel context", `retry_tactics` prepares the environment, and the declaration
starts again. What was elaborated before the first tactic is done twice, whatever it cost. Each thread that takes part
in a module does this for itself.

`scripts/perf why recip_step lib/std/analysis/calculus/derivative.hthr` shows it: a quarter of that proof's time goes
to the first start.

Over the library it is small today: 1,186 such starts take 3% of the time for declarations in std, and 1,317 take 1%
in x86 (2026-12-23). But it is work done for nothing, and it grows with the library.

`omega::requested` already says from the syntax which declarations use tactics, so the environment can be prepared
before the first start. Things to watch:

- `linarith` has two orders of `Nat`. `retry_tactics` picks one from how the first start failed
  (`MISSING_ARITHMETIC`), so that choice needs another source.
- Preparing copies declarations that the thread hasn't copied yet. It should still happen only for a declaration that
  has a tactic, and not before its imports are loaded (`settled`).

## Log

- 2026-12-23: A theorem or function whose source shows a tactic now starts with the tactics' environment
  (`Module::begins_with_tactics` in `crates/elab-v2-arena/src/omega.rs`), and a tactic gives up at once if an import is
  still to come. Checking `std/analysis/calculus/derivative.hthr` again takes 22% fewer instructions, a cold check of std
  and x86 1.3% fewer steps of the elaborator.

  These still start twice: proofs that name `linarith` or `linarith_chain`, since how the first start fails picks the
  order of `Nat`; and those that need the environment without naming a tactic, such as a loop's proofs, a default
  argument with a tactic, or a condition about numbers. A module without `std::num` keeps the old way too.
