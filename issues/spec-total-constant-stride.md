---
title: Recognize safe constant-stride countdowns in SpecTotal automation
status: closed
labels: [ownership,loops,proofs]
area: heather-in-heather
milestone: [nh-ownership,self-lexer]
created: 2026-12-13
updated: 2026-12-24
---

The [slot reader](../lib/lang/lexer/lexer_slot.hthr) in [[self-lexer-linked]]
reads three-byte UTF-8 subscripts after a two-byte dot. A direct loop over
the remaining length passed the source termination check but
`generate prove_spec_total` failed at `auto_check_range(..., 1, 1) = True`.

```heather
let mut left: u64 = text.len_u64();
while 4 < left decreases left.toNat() {
    // Read text[text.len_u64() - left + 4], check the digit, update the index.
    left := left - 3;
}
```

[spec_auto](../lib/lang/ownership/spec_auto.hthr) recognizes `RDown` from
`0 < counter` and checks the back edge against `TSub1`. The current reader
uses a byte loop and skips two prefix bytes per digit. Its agreement
proof groups three iterations into one decimal step.

A useful extension would infer a descending rank for literal guards and
positive constant strides where the guard guarantees no underflow. Exercise
`4 < left` with a decrement of 3 and reject a decrement of 6 under that
guard. Keep the existing unit-step cases and the checked certificate.

## Log

- 2026-12-24: Closed: done. A loop that counts down by 3 while 4 < left needs no decreases and is read. lib/native/read.hthr; tried `while 4 < left { left := left - 3; }` with `by read`
