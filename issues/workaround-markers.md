---
title: Report workaround markers whose issue is closed or missing
status: open
labels: [tooling,meta,tracker]
area: infrastructure
created: 2026-11-02
updated: 2026-12-24
---

[The agent policy](../docs/agent-policy.md#4-mark-every-workaround) says that every workaround names the issue that would
remove it, and that whoever closes the issue removes the workarounds. Nothing checks this. On 2026-12-24 there is one marker,
in `lib/x86/Thread/Programs/Machine.hthr`:

```
// workaround: [[import-order-breaks-tactics]]. This has to come before `Assumptions`.
```

If that issue is closed tomorrow, nobody hears about this line.

## Work

- `scripts/issue check` reads `crates/`, `lib/`, `scripts/` and `examples/` for these markers. It reports a name that
  doesn't exist, and a marker whose issue is closed.
- `scripts/issue show NAME` lists the workarounds that name the issue, with file and line, so that you see them before you
  close it.

Counts for each milestone and a rule about when a milestone may be `done` were part of the first idea. They can wait until there
are enough markers to count.

The first version: `git show legacy-final-2026-12:issues/workaround-markers.md`.
