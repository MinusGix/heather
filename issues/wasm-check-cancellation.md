---
title: Stop a running check in the browser without losing the session
status: closed
labels: [wasm,web]
area: infrastructure
created: 2026-12-09
updated: 2026-12-23
---

A check in the web module runs synchronously in a worker and cannot be
interrupted. The page's only lever is to terminate the worker after a
timeout (60 s, `web/src/app.js`) and start a fresh one, replaying the
session's modules (`HeatherHost`). That loses the cached import prefix,
so with a library closure ([[wasm-library-bundle]]) the next check pays the
whole closure again. Superseded edits also cannot stop a check in flight;
the page only coalesces queued ones.

## Options

- **A deadline the elaborator already reads**: `policy.probe_deadline`
  (an `Instant`) is consulted in the hot loops of checking, `omega`,
  `bv_term` and the counterexample search (`heather probe`'s per-attempt
  timeout). Setting it per check from the session gives a bounded check with
  a clean error, the elaborator intact. Cheapest; does not cover a user's
  "stop now".
- **A shared cancellation flag**: a `SharedArrayBuffer` word the page sets
  and the elaborator polls where it polls the deadline. Needs cross-origin
  isolation (COOP/COEP headers) for `SharedArrayBuffer`, which a static host
  may not set ([[wasm-threads]] needs the same).
- **Discard the root only**: when a check is abandoned, keep the prefix
  elaborator (it is cloned before the root is checked, so it is intact);
  only a trap or a terminated worker loses it.

Start with the deadline, and make the page's watchdog a backstop.

## Log

- 2026-12-09: the shared flag is in, for the page and the LSP alike; the kernel and the deadline remain (below).
  `Elaborator::set_interrupt` takes a callback (`heather_elab::Interrupt`)
  that is asked at every check (`checking.rs`, beside the info tree's
  record), before each module item, and wherever `probe_deadline` is
  (`Policy::halted`). Once it answers `true` the check refuses and
  `check_module_source` returns soon; `Elaborator::interrupted` tells the
  driver to drop what it got. `crates/web`'s `Session::set_interrupt` marks
  the report `interrupted` (never `ok`, never `solved`), keeps the last
  complete check's info tree, and never caches an import prefix built
  while interrupted. The wasm module asks the import `heather.interrupted`
  once `heather_watch_interrupt(1)` is called; the page creates an
  `Int32Array` over a `SharedArrayBuffer` when `crossOriginIsolated`, hands
  it to the worker, clears it before each check and sets it on every edit
  while a check runs (`Checker.supersede`). Without isolation it is off and
  the watchdog alone stops a check. `heather-lsp`'s reader thread sets an
  `AtomicBool` when an edit, a close or the end arrives; an interrupted
  buffer check publishes nothing and is checked again after the batch.
  Left open: a kernel check already started runs to its end (the kernel
  has no interrupt, only fuel), and so does one tactic step evaluating a
  long computation between host requests; the page's hosting must send
  COOP/COEP (`docs/infrastructure/web-build-design.md` §6) for the flag to
  exist; and the deadline option, a per-check budget a page could offer as
  a setting, is still unwired.
- 2026-12-23: Closed: merged into [[wasm-build]]. Part of bringing the page back
