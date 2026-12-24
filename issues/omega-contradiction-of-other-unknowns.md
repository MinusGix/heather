---
title: `omega` overlooks hypotheses that contradict each other when the goal is about something else
status: open
labels: [tactics,omega]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while writing [lib/std/number](../lib/std/number.hthr).

```heather
theorem contra(a, b, d: ℕ, h: d * a + 1 <= d * a): a <= b { by omega }
// omega: counterexample to a <= b [b = 0, a = 1]
```

`h` can't be, so anything follows. It seems to be left out because it shares no unknown with the goal, once `d * a` is an unknown of its own. The same goal is proved after `false_elim(by omega)`, but the message points away from that.

## Done when

`contra` checks.
