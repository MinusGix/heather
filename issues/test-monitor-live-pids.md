---
title: Keep test interruption responsive with thousands of exited processes
status: closed
labels: [testing,performance]
area: infrastructure
created: 2026-12-30
updated: 2026-12-30
---

On this Cloud worker, scripts/test --checks failed Runner.test_interrupt_stops_what_is_running. The same test failed on clean master 89a28c84b94662509efc8ab8b4d810ef774fde97 with the workspace build running alongside. Run python3 scripts/test-run-test-binaries.py -v to reproduce the seven tests.

Each memory sample and the interrupt handler read a stat file for every process on the worker. About 4,750 entries belonged to exited processes waiting for their parent to collect them. Fewer than 50 processes were live. A scan could outlast the one-second child in the interruption test. The full run had also exhausted the CPU budget for the monitor itself.

Keep accounting for the complete trees of running binaries. Avoid visiting every exited process when Linux can enumerate the live processes in the worker. Preserve the original scan if that list cannot cover the worker, and keep the interrupt and memory tests.

## Resolution

For a worker in a single visible cgroup v2 leaf, sample the live members listed in `cgroup.procs`. Deduplicate the list, since Linux can return a PID twice. The existing tree walk and per-process RSS readings still determine the cost of each job. Use the previous scan where the group has descendants, the runner is outside that group or the files are unavailable.

On the same worker three scans covering a running child took 0.18 to 0.36 CPU seconds each for 4,805 process entries. Reading the 50 live members took 0.0018 to 0.0033 CPU seconds per scan. The interruption test now passes with the build still running. The runner tests cover the fallback paths and repeated PIDs.
