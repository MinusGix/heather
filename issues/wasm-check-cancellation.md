---
title: Stop a running check in the browser without losing the session
status: open
labels: [wasm,web]
area: infrastructure
created: 2026-12-09
updated: 2026-12-09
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
