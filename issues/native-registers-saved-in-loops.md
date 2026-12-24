---
title: Registers of the caller are saved again in each round of a loop
status: closed
labels: [k1,native,registers,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. A register that the caller wants back is a word like any other, so it goes to the stack where a register is first needed.
If that is inside a loop, it is saved and fetched back in every round. This is the inner loop of a matrix product
(`matmul_32` in [bench](../bench/README.md), with the reader of [[native-reader-one-loop-for-all-values]]):

```
    cmp r11,0x20
    jae .L4
    mov QWORD PTR [rsp+0x8],r15     ; saved
    mov r15,r11
    add r15,0x1
    mov QWORD PTR [rsp+0x10],r14    ; saved
    mov r14,0x20
    mov QWORD PTR [rsp+0x18],r13    ; saved
    …
    mov r13,QWORD PTR [rsp+0x18]    ; and back
    mov r14,QWORD PTR [rsp+0x10]
    mov r15,QWORD PTR [rsp+0x8]
    jmp .L3
```

Nothing in this loop needs the stack if the three are saved once at the start. By hand that is 17 instructions for a round and not 24. SHA-256 does
it with four registers in each of its 64 rounds: 107 instructions for a byte and not 118, and 6 to 18% of the time. `add_big` saves a
register that nothing else uses, for a word that it needs for one instruction. The code by hand is in [bench/what-if/save](../bench/what-if/save).

Section 10 of the [design](../docs/native/compiler-design.md) already plans that a spill costs more the deeper its loop is. A word that is needed after the
loops, and not in them, should go to the stack before the outermost one.

**Done when** `matmul_32` has no saves inside its loops.

## Log

- 2026-12-24: The plan looks at a whole loop before it chooses places. A word that only waits for the end goes to a slot before the loop, if registers run out. With the reader of claude/fervent-gauss-9xhxga, `matmul_32` has no saves in its loops: 17.5 instructions for a product and not 23.7, 3.3 cycles and not 4.1. `sha256_block` has 106.9 for a byte and not 117.6. See "Words in a loop" in docs/native/compiler-design.md.
