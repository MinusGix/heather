---
title: cs_grind: >10,000-request blowup on `RingBuffer::push_back(v).view().len() = r.view().len() + 1`
status: closed
labels: [tactics,grind,perf]
area: tactics
created: 2026-12-07
updated: 2026-12-07
---

In `lib/_tests/std/data/view_prototype_tests.hthr`, proving:

```heather
theorem rb_push_len_via_view_grind<V>(r: RingBuffer<V>, v: V, room: ∥r.len() < r.cap()∥):
    r.push_back(v, room := room).view().len() = r.view().len() + 1
```

via `by cs_grind_with([], [RingBuffer::push_back_view(r, v, room)])` spins until
hitting the 10,000-request tactic limit (`the tactic made more than 10000
requests without finishing`), whereas bare:

```heather
by grind_with([RingBuffer::push_back_view(r, v, room), List::len_append(r.view(), [v])])
```

closes the exact same goal immediately.

Likely culprit: interaction between the `View::view` class projection,
`RingBuffer`'s registered `GrindRule`s, and `seq_frame` / `rule_fire` looping
without marking progress or exhausting the blackboard before trying
`List::len_append` + `grind`.

## Done when

- `by cs_grind_with([], [RingBuffer::push_back_view(r, v, room)])` closes
  `rb_push_len_via_view_grind` quickly (well under the request budget) without
  spinning.
