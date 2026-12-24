---
title: A stored constant goes through a register
status: open
labels: [k1,native,machine-code,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A store takes its value from a register, so a constant is moved there first. This is the inner loop of `sieve` in [bench](../bench/README.md):

```
.L1: mov r9d,0x1
     mov BYTE PTR [rax+rdi*1],r9b     ; mov BYTE PTR [rax+rdi*1],0x1
     add rdi,rsi
     cmp rdi,r8
     jb .L1
```

The processor has a store with a constant in it, for 8, 16 and 32 bits, and for 64 bits if the constant fits in 32 with its sign.
A comparison and an addition take a constant like this already.

By hand ([bench/what-if/constants](../bench/what-if/constants/sieve.s)) it is 6.1 instructions for a byte and not 7.5. That is 1.41 cycles and not 1.53 with 16 KB, 4% less with 512 KB, and no difference with
16 MB. It also leaves a register free.

The same for a multiplication, `lea rcx,[rcx+rcx*4]` and `add rcx,rcx` for `* 10`, and for a wide constant that is written twice, brought nothing clear in `parse_decimal`:
3 to 4% less for the larger sizes, and more for the smallest. So they aren't part of this.

**Done when** the inner loop of `sieve` has four instructions.
