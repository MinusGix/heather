---
title: Four words that wait for the end of SHA-256's loop are saved in each round
status: closed
labels: [k1,native,registers,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. With rotations in one instruction, `sha256_block` in [bench](../bench/README.md) takes 84 instructions for a byte, and `gcc -O2` 61. In cycles it is 1.2 to 1.3 times gcc's.

One round of the compiler's code stores six words on the stack and reads eight back:

- `rsi`, `rcx`, `r9` and `r10` hold words that are needed only after the loop. Each round saves them, uses the registers for intermediate results, and fetches them at its end
- two of the eight values of the hash stay on the stack, and one moves from slot to slot in each round

By hand, with the four saved once before the loop and fetched after it ([bench/what-if/save](../bench/what-if/save/sha256_block.s)):

| | instructions for a byte | cycles with 256 bytes | 8 KB | 256 KB |
| --- | --: | --: | --: | --: |
| today | 84 | 13.8 | 14.5 | 15.6 |
| saved before the loop | 76 | 12.8 | 13.4 | 13.7 |
| `gcc -O2` | 61.5 | 11.2 | 11.4 | 11.8 |

[[native-registers-saved-in-loops]] did this for two other words of the same loop. So the plan gives a slot to some of the words that wait, but not to all that a round needs the registers of.

The rest of the distance to gcc is mostly copies between registers, since the eight values change places in each round. Unrolling two or more rounds would save those, which is the optimizer's part.

**Done (2026-12-24).** The optimizer puts the code after a loop into the branch that leaves it, and the plan counted what that code reads as used in the loop. So nothing seemed to wait. Now only what is read on a way that comes round again counts. All values of the hash are in registers, too. An operation whose first operand is needed later goes over the second one if it can, which saved four copies more. It is 70.2 instructions for a byte, and 12.8 cycles with 256 bytes where `gcc -O2` takes 11.0.

**Done when** no round of `sha256_block` saves a word that only waits for the end.
