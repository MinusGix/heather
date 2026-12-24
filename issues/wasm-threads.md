---
title: Threads in the WebAssembly build: parallel kernel workers and the tactic machine
status: closed
labels: [wasm,web,performance]
area: infrastructure
created: 2026-12-09
updated: 2026-12-23
---

The WebAssembly build is single-threaded (`wasm32-wasip1`): the kernel
gate runs at one worker (`crates/elab/src/pool.rs`), and tactic trees run
on the kernel's evaluator instead of the untrusted machine, because the
machine runs on a thread of its own and talks to the host over channels
(`crates/elab/src/host.rs`, `Evaluation::DEFAULT`). Both are outcome-neutral
and cost only speed ([[wasm-build]]). The threaded machine used to be the
default there too and panicked the module ("failed to spawn thread") on the
first tactic that ran; the gate is that panic's fix.

## Two separate costs

1. **The tactic machine.** Its dialog with the host is a coroutine written
   with a thread and two channels. Without threads it could run on the
   calling thread if the host/machine exchange were inverted (the machine
   as a resumable state machine the host steps), which also suits native.
   Measure first: how much slower are tactic-heavy library modules with
   `HEATHER_READS=kernel` natively? If the difference is small, leave it.
2. **Kernel workers.** Parallel gating needs `wasm32-wasip1-threads` (or
   `wasm32-unknown-unknown` with atomics), a `SharedArrayBuffer` memory, a
   worker per thread spawned by the page's WASI shim
   (`wasi-thread-spawn`), and cross-origin isolation (COOP/COEP headers).
   Natively the gate takes `sums.hthr`'s closure from about 9 CPU-seconds
   to 6.4 s of wall time at 8 workers; the gain in a browser is that ratio
   at best.

Neither blocks a tutorial: levels check in milliseconds.

## Log

- 2026-12-23: Closed: merged into [[wasm-build]]. Part of bringing the page back
