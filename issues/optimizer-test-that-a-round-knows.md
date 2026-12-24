---
title: A loop tests again what its first test said
status: open
labels: [native,compiler,optimizer]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`while i.toNat() + 16 <= n.toNat()` can't overflow, so the code asks two things: `16 <= n`, and then `i <= n - 16`.
The first has the same answer in every round. The loop asks it again each time:

```
32: cmp    rax, rcx       ; i <= n - 16
35: ja     79
    …
62: add    rcx, 0x10
66: mov    edx, 0x10      ; 16 <= n, which was tested before the loop
6b: cmp    rdx, rsi
6e: jbe    32
```

In `bench/programs/checksum` these are 3 of the 14 instructions of a round. Every loop that takes
several items at a time has such a test, and so has any loop with a test on values that it doesn't change.

## What would help

The body of the loop is only reached if the test held. Nothing in the test changes in the loop. So where the
loop comes back, the answer is known, as a fact is that holds after a branch. The optimizer has facts about the
order of words after a test (`lib/native/optimize/facts.hthr`). This one has to live from the start of a round
to its end.

## Done when

The round of `checksum` tests once, and `bench/programs.toml` has the smaller number of instructions.
