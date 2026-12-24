---
title: A precondition that always holds is still tested at each call from C
status: open
labels: [native, perf]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`checksum` in the race has the precondition `fits: len(xs) < 2 ^ 64`, which the library's loops with lanes ask for. Every caller from C goes through a test of it, and the test is this:

```text
checksum::preconditions:
    mov  eax, 1
    ret
checksum:
    call checksum::preconditions
    cmp  eax, 0
    jne  …
    ud2
```

The optimizer has worked out that it is always `true`. So the call, the comparison and the jump could go away, 5 instructions for each call. That matters for short lists, where the whole call takes 5 to 10 cycles.

*An idea:* after the optimizer, look whether the code of the tests is only a jump with a constant that says yes. Then the exported function needs no guard, and `exported_tested` in the proof becomes the case without one.

## Done when

`checksum` starts with its own code, and the output still lists the precondition as one that always holds.
