---
title: `false_elim(by omega)` leaves a universe unsolved
status: open
labels: [elaborator,tactics]
area: language
created: 2026-12-22
updated: 2026-12-22
---

In an arm that can't be reached, `false_elim(by omega)` fails with "unsolved universe" (2026-12-22), because the tactic runs before anything says in which universe `Empty` is.
Naming the proof works, as in `tested_twice` in [shapes.hthr](../lib/native/examples/shapes.hthr):

```heather
{ let no: Empty = by omega; false_elim(no) }
```

## Done when

`false_elim(by omega)` checks there.
