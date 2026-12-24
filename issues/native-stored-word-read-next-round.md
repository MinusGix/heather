---
title: A word that the next round of a loop reads waits four cycles if its address has an index
status: closed
labels: [k1,native,machine-code,performance]
area: heather-in-heather
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

For machine code. One pass of bubble sort stores the larger word, and the next round reads it. An Intel processor can hand such a word over without the cache, but only if neither address has an index.
This is the loop of `bubble_pass` in [bench](../bench/README.md), and what somebody would write by hand. Two instructions differ, and the round has two more:

```
L2:                                      L2:
                                             lea r10,[rdi+rax*4]
    mov ecx,DWORD PTR [rdi+rax*4]            mov ecx,DWORD PTR [r10]
    lea r8,[rax+0x1]                         lea r8,[rax+0x1]
    mov r9d,DWORD PTR [rdi+r8*4]             mov r9d,DWORD PTR [rdi+r8*4]
    cmp r9d,ecx                              cmp r9d,ecx
    jae L3                                   jae L3
    mov DWORD PTR [rdi+rax*4],r9d            mov DWORD PTR [rdi+rax*4],r9d
                                             lea r11,[rdi+r8*4]
    mov DWORD PTR [rdi+r8*4],ecx             mov DWORD PTR [r11],ecx
```

```bash
scripts/race --with address=bench/what-if/address bubble_pass heapsort
```

| for a word, 4,096 words | cycles |
|---|--:|
| as it is | 4.9 |
| `lea` for the load and for the store ([address](../bench/what-if/address/bubble_pass.s)) | 1.8 |
| one `lea`, and the store goes to `[r10+0x4]` | 1.7 |
| a pointer that is stepped and carried through the loop | 1.6 |
| `lea` for the load only, or for the store only | 4.8 |
| index and distance: `[rdi+rax*4+0x4]` for the second word | 4.8 |
| gcc -O2, with a pointer | 1.3 |

So the optimizer has nothing to do here: a pointer that the loop carries is hardly better than an address that is computed in the round. The intermediate language doesn't need pointers for this.

**What is needed.** The plan writes the address of an access into a register first, with one `lea`, if the access is one of such a pair:

- a load at place `i` of a buffer, where `i` is a value that the loop carries, and
- a store at place `j` of the same buffer in the same loop, where a jump back to the start passes `j` for `i`, and
- the round is short, say less than 20 instructions on its longest way.

The first two can be read off the program. `j` may be the same value or one that is the same number, such as a second `i + 1`. The third is a guess, and it matters: `heapsort` has such a pair too, when a word sinks (`i := k`).
But its round has about 30 instructions and jumps that nobody can predict, so nobody notices the four cycles. There the two `lea` make it 5 percent slower ([address](../bench/what-if/address/heapsort.s)). These two are the only programs of the race with a pair.
All other accesses keep their index, since a `lea` costs an instruction and gains nothing. The register of a loaded word can hold its address before, so the load needs none of its own.

**Done when** `bubble_pass` takes less than two cycles for a word with 4,096 words, and no other program of the race has more instructions.

## Log

- 2026-12-24: `machine/ahead` finds the pairs, and the address of the load and of the store is worked out first. `bubble_pass` takes 1.67 cycles for a word with 4,096 words and not 4.93, with one instruction more. No other program of the race has more. See "A stored word that the next round reads" in docs/native/compiler-design.md.
