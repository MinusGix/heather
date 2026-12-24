---
title: An arm that goes on with a loop jumps to the loop's test, and that jumps back
status: closed
labels: [k1,native,machine-code,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. The test for the next round stands once, at the end of the loop. If the body has several arms, all but the last one jump there first. In `utf8_valid` of
[bench](../bench/README.md) a letter by itself is the most common case, and takes two jumps:

```
      add rax,0x1                         add rax,0x1
      jmp L27                             cmp rax,rdx
      …                                   jb L2
L27:                                      jmp L28
      cmp rax,rdx
      jb L2
L28:
```

With the code on the right, made by hand and nothing else changed, 16 KB of text take 2.0 cycles for a byte. With the code on the left they take 3.4 to 4.1, depending on where the function starts
([[native-loop-placement]]), and gcc's take 1.3. From 512 KB on there is no difference, since memory decides there.

```bash
scripts/race --with bottom=bench/what-if/bottom utf8_valid
```

The test is two instructions here, but a loop's test can be longer, so it needs a limit. The optimizer can't say it, since the test is a part of the round and not of the arm.

**Done when** `utf8_valid` takes one jump for a letter, and the race gets no longer code elsewhere without being faster.

## Log

- 2026-12-24: The test stands at the end of each arm if it has at most two instructions (`with_tests` in `machine/order`). `order_right` holds for any list of pieces, so nothing new had to be proved. `utf8_valid` with 16 KB takes 1.70 cycles for a byte and not 3.81, and 7.76 instructions and not 8.64. No program of the race has more instructions.
