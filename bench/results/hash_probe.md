# hash_probe: multiply, mask, and load from memory that isn't in the cache

2026-12-24 04:33 UTC, commit 0d0b992e7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice, for the place and for the number of tries. Most of the time goes into jumps that nobody can predict, so it costs only 16% more than gcc. **This was written for older machine code.**

Cycles for one lookup: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 2,048 | 48.81 (49.07) | 43.19 (43.47) | 43.06 (43.19) | 46.24 (47.59) |
| 65,536 | 52.94 (56.45) | 44.93 (45.44) | 44.58 (45.61) | 47.57 (49.22) |
| 2,097,152 | 73.92 (77.11) | 60.30 (63.45) | 58.38 (61.41) | 61.59 (67.41) |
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
    1.00  call 4023b6 <hash_probe+0x76>          1.00  movabs rax,0x9e3779b97f4a7c15
    1.00  cmp eax,0x0                            1.00  imul rax,rdx
    1.00  jne L1                                 1.00  shr rax,0x20
          ud2                                    1.00  and rax,rsi
L1:                                              1.00  mov rcx,QWORD PTR [rdi+rax*8]
    1.00  movabs rax,0x9e3779b97f4a7c15          1.00  test rcx,rcx
    1.00  mov rsi,rcx                            1.00  je L3
    1.00  imul rsi,rax                           0.84  cmp rdx,rcx
    1.00  shr rsi,0x20                           0.84  jne L2
    1.00  and rsi,rdx                            0.41  ret
    1.00  mov rax,0x0                                  nop DWORD PTR [rax+0x0]
L2:                                          L1:
    2.41  mov r8,rsi                             1.09  cmp rcx,rdx
    2.41  and r8,rdx                             1.09  je L3
    2.41  mov r9,QWORD PTR [rdi+r8*8]        L2:
    2.41  cmp rax,rdx                            1.41  add rax,0x1
    2.41  jae L5                                 1.41  and rax,rsi
    2.41  cmp r9,rcx                             1.41  mov rcx,QWORD PTR [rdi+rax*8]
    2.41  jne L3                                 1.41  test rcx,rcx
    0.53  mov rax,r8                             1.41  jne L1
    0.53  jmp L6                             L3:
L3:                                              0.59  ret
    1.88  cmp r9,0x0                                   xchg ax,ax
    1.88  jne L4
    0.47  mov rax,r8
    0.47  jmp L6
L4:
    1.41  add rsi,0x1
    1.41  add rax,0x1
    1.41  jmp L2
L5:
          mov rax,r8
L6:
    1.00  ret
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setb al
    1.00  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`code` in bench/programs.toml is `14b561f944c20cb0` for this machine code.
