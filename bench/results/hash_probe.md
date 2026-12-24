# hash_probe: multiply, mask, and load from memory that isn't in the cache

2026-12-24 07:06 UTC, commit 74d79f5b5 with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop with one load. Unlike the C program, it also counts how often it has tried, since a table without a free place would keep it going forever. Most of the time goes into jumps that nobody can predict.

Cycles for one lookup: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 2,048 | 53.51 (57.38) | 43.03 (47.63) | 40.42 (43.29) | 42.23 (48.60) |
| 65,536 | 56.92 (64.87) | 44.29 (51.99) | 41.71 (45.48) | 48.12 (52.86) |
| 2,097,152 | 92.52 (133.17) | 65.04 (79.59) | 67.06 (75.16) | 71.71 (90.93) |
| instructions | 40.81 | 18.91 | 18.91 | 22.78 |
| bytes of code | 132 | 62 | 61 | 78 |

## Heather

```heather
// Look up a key in a table with open addresses. 0 marks a free place, and the
// table has a power of two places. The answer is the place of the key, or that
// of the free one where the search ended.
import std::word;

fn mixed(key: u64) → u64 { (key * 0x9e3779b97f4a7c15) >> 32 }

fn hash_probe(keys: List<u64>, mask, key: u64, fits: mask.toNat() < len(keys)) → u64 {
    let mut i = mixed(key) & mask;
    let mut tried = 0;
    while tried < mask && keys[i & mask] != key && keys[i & mask] != 0 {
        i := i + 1;
        tried := tried + 1;
    }
    i & mask
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* The table has mask + 1 places, and 0 marks a free one. */
size_t hash_probe(const uint64_t *keys, size_t mask, uint64_t key) {
    size_t i = key * 0x9e3779b97f4a7c15 >> 32 & mask;
    while (keys[i] != key && keys[i] != 0) i = (i + 1) & mask;
    return i;
}
```

## Machine code

In front of each instruction is how often it runs for one lookup. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                              1.00  movabs rax,0x9e3779b97f4a7c15
    1.00  movabs rax,0x9e3779b97f4a7c15          1.00  imul rax,rdx
    1.00  mov rsi,rcx                            1.00  shr rax,0x20
    1.00  imul rsi,rax                           1.00  and rax,rsi
    1.00  shr rsi,0x20                           1.00  mov rcx,QWORD PTR [rdi+rax*8]
    1.00  and rsi,rdx                            1.00  test rcx,rcx
    1.00  mov rax,0x0                            1.00  je L3
L2:                                              0.84  cmp rdx,rcx
    2.41  mov r8,rsi                             0.84  jne L2
    2.41  and r8,rdx                             0.41  ret
    2.41  mov r9,QWORD PTR [rdi+r8*8]                  nop DWORD PTR [rax+0x0]
    2.41  cmp rax,rdx                        L1:
    2.41  jae L5                                 1.09  cmp rcx,rdx
    2.41  cmp r9,rcx                             1.09  je L3
    2.41  jne L3                             L2:
    0.53  mov rax,r8                             1.41  add rax,0x1
    0.53  jmp L6                                 1.41  and rax,rsi
L3:                                              1.41  mov rcx,QWORD PTR [rdi+rax*8]
    1.88  cmp r9,0x0                             1.41  test rcx,rcx
    1.88  jne L4                                 1.41  jne L1
    0.47  mov rax,r8                         L3:
    0.47  jmp L6                                 0.59  ret
L4:                                                    xchg ax,ax
    1.41  add rsi,0x1
    1.41  add rax,0x1
    1.41  jmp L2
L5:
          mov rax,r8
L6:
    1.00  ret
L7:
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setb al
    1.00  ret
a call starts here:
    1.00  call L7
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`code` in bench/programs.toml is `3fe5038c4822c7f0` for this machine code.
