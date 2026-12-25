---
title: After the large blocks, one of half the size would help short texts
status: closed
labels: [native, perf, optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-25
---

A loop over lanes takes 32 bytes in a round, and then up to 31 one by one. With one block of 16 in between, a sum of bytes takes this many cycles for a call, in the first cache:

| Bytes | plain | blocks of 16 | of 32, as today | **of 32, then one of 16** |
| --- | --: | --: | --: | --: |
| 8 | 8 | 11 | 11 | 11 |
| 15 | 17 | 20 | 20 | 20 |
| 16 | 17 | 5 | 21 | 8 |
| 31 | 21 | 19 | 25 | 15 |
| 48 | 42 | 8 | 21 | 7 |
| 63 | 50 | 21 | 25 | 20 |
| 100 | 66 | 12 | 11 | 12 |
| 4,000 | 2,416 | 148 | 96 | 96 |
| mixed, up to 32 | 25 | 23 | 32 | 22 |
| mixed, up to 64 | 35 | 28 | 37 | 29 |
| mixed, up to 256 | 80 | 37 | 43 | 37 |

So it is as good as 16 for short texts and as good as 32 for long ones, and nowhere worse than today. The loop was written by hand with `Lanes::load` and compiled as it is, so machine code has all it needs. Words of 32 bits weren't measured. There at most seven are left, not 31.

## How

`Lanes::rounds` in `lib/std/data/lanes/rounds.hthr` is a loop over blocks, and then the plain loop from there. Its theorem, `blocks_same`, holds from any place on. So the second block is the same theorem once more, for half the lanes, and no new proof about any operation.

- `Lanes::Count` gets a second number, 16 for `u8` and 0 for none. It can't always be half: of a list of `u32` that is added up in a `u64`, two lanes are half a register, and that has no code.
- The block comes once, with `if` and not with `while`, since there can't be two.

## Done when

A plain loop over bytes does this with `import native::vectors`, and `docs/native/vectors-in-the-source.md` has the numbers.

## Log

- 2026-12-25: Built for the loops that native::vectors finds, for u8 and u16. With u32 it was slower for mixed lengths. A list without a large block doesn't go into lanes at all now, which saves one or two cycles for every type. Lanes::each_by stays as it is, since whoever writes a number there means it.
