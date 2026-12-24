---
title: Keep the count of a shift in rcx during a loop
status: closed
labels: [native,perf,registers,machine-code]
area: heather-in-heather
milestone: [nc-way-down]
created: 2026-12-24
updated: 2026-12-24
---

A shift by a variable takes its count from `cl`. The plan of the registers doesn't know that beforehand. So `rcx` holds something else, and each round moves that away and back.
This is from the last loop of [radix_sort](../bench/programs/radix_sort/radix_sort.hthr), where the count is the same in all rounds:

```
today                              by hand
mov r13d,DWORD PTR [rdx+r13*4]     mov r13d,DWORD PTR [rdx+r13*4]
mov r14,rcx
mov rcx,r9
mov r9,r13                         mov r14d,r13d
shr r9d,cl                         shr r14d,cl
mov r15,r14
mov r14,r9
mov r9,rcx
mov rcx,r15
movzx r14d,r14b                    movzx r14d,r14b
```

| cycles for a word | 4,096 words | 131,072 | 1,048,576 | instructions |
| --- | --: | --: | --: | --: |
| today | 22.3 | 23.1 | 30.5 | 142 |
| [by hand](../bench/what-if/shift/radix_sort.s) | 16.1 | 19.2 | 30.5 | 106 |
| `gcc -O2` | 17.2 | 20.0 | 32.2 | 91 |

The moves wait for nothing. They cost because only six instructions come in in a cycle. The [model of the processor](../docs/native/processor-model-design.md) says 15.97 cycles for the
code by hand, and it takes 16.0.

## What was done

For the plan, a shift by a word is like a call that uses up `rcx` alone. All other words that live in the loop stay out of it, and the count asks for it. If a second count is needed in the same loop, neither gets it, since one move for each shift is cheaper than three.
`radix_sort` takes 106 instructions for a word, and 16.6 cycles at 4,096 words, where gcc took 17.4 in the same run. `rax` and `rdx` around `div` and `mul` [go the same way](../docs/native/compiler-design.md#words-in-a-loop).
