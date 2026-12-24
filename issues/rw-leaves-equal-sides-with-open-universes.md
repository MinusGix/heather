---
title: `by rw(…)` leaves a goal with equal sides when a universe is still open
status: open
labels: [k1,tactics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`by rw(h)` proves the goal if both sides are the same after the last rewrite. It doesn't if the theorem is still finding out in which universe a type is, although `Refl()` proves the same goal.

*Example:* `HashMap::ext` in [`lib/std/memory/hash_map.hthr`](../lib/std/memory/hash_map.hthr). `V` has no type in the source, so it is `V: Sort(u12)` at that point.

```heather
have counts: m.table.count = n.table.count := by rw(m.size_map(), n.size_map(), same);
```

gives "rw could not prove the equality", and the goal that is left prints the same term on both sides. This is accepted:

```heather
have counts: m.table.count = n.table.count := {
    rw(m.size_map(), n.size_map(), same);
    Refl()
};
```

Seen in `claude/next` 7a5807d67, where two branches met: one made `FinMap` general in the universe of its values, and the other added `HashMap`. Each passed alone. The message doesn't help, either: it prints no universes, so
nobody can see what differs.

**Done when** `by rw(…)` accepts what `rw(…); Refl()` does, and the workaround in `HashMap::ext` is gone.
