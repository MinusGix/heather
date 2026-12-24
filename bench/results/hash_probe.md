# hash_probe: multiply, mask, and load from memory that isn't in the cache

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop with one load. Unlike the C program, it also counts how often it has tried, since a table without a free place would keep it going forever. Most of the time goes into jumps that nobody can predict. **This was written for older machine code, with 39.41 instructions.**

Cycles for one lookup: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 2,048 | 50.11 (48.76–51.19) | 44.26 (43.49–44.42) | 44.18 (43.94–44.46) | 45.82 (45.13–46.45) |
| 65,536 | 54.31 (53.04–56.84) | 43.32 (42.86–45.29) | 43.14 (42.87–45.20) | 48.54 (46.96–49.39) |
| 2,097,152 | 85.28 (82.04–86.50) | 66.57 (62.06–71.85) | 68.09 (61.91–72.22) | 73.67 (68.14–85.40) |
| instructions | 38.41 | 18.91 | 18.91 | 22.78 |
| bytes of code | 144 | 62 | 61 | 78 |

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
Heather                                    gcc -O2
L1:                                            1.00  movabs rax,0x9e3779b97f4a7c15
    1.00  movabs rax,0x9e3779b97f4a7c15        1.00  imul rax,rdx
    1.00  imul rax,rcx                         1.00  shr rax,0x20
    1.00  shr rax,0x20                         1.00  and rax,rsi
    1.00  and rax,rdx                          1.00  mov rcx,QWORD PTR [rdi+rax*8]
    1.00  mov esi,0x0                          1.00  test rcx,rcx
    1.00  mov r8,rax                           1.00  je L3
    1.00  and r8,rdx                           0.84  cmp rdx,rcx
    1.00  mov r9,QWORD PTR [rdi+r8*8]          0.84  jne L2
    1.00  cmp rsi,rdx                          0.41  ret
    1.00  jae L5                                     nop DWORD PTR [rax+0x0]
L2:                                        L1:
    2.41  cmp r9,rcx                           1.09  cmp rcx,rdx
    2.41  je L3                                1.09  je L3
    1.88  cmp r9,0x0                       L2:
    1.88  je L4                                1.41  add rax,0x1
    1.41  add rax,0x1                          1.41  and rax,rsi
    1.41  add rsi,0x1                          1.41  mov rcx,QWORD PTR [rdi+rax*8]
    1.41  mov r8,rax                           1.41  test rcx,rcx
    1.41  and r8,rdx                           1.41  jne L1
    1.41  mov r9,QWORD PTR [rdi+r8*8]      L3:
    1.41  cmp rsi,rdx                          0.59  ret
    1.41  jb L2                                      xchg ax,ax
          jmp L5
L3:
    0.53  mov rax,r8
    0.53  jmp L6
L4:
    0.47  mov rax,r8
    0.47  jmp L6
L5:
          mov rax,r8
L6:
    1.00  ret
L7:
    1.00  mov eax,0x0
    1.00  cmp rdx,rsi
    1.00  setb al
    1.00  ret
a call starts here:
    1.00  call L7
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
```

`instructions` in bench/programs.toml is 38.41 for this machine code.
