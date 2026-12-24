# dot: two lists in step, and a multiplication

2026-12-24 09:24 UTC, commit 1297548e1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop, as with gcc. Two of the ten instructions clear upper halves that are clear already, and gcc needs neither. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.01 (1.01) | 1.01 (1.01) | 0.52 (0.52) | 0.72 (0.72) |
| 65,536 | 1.02 (1.02) | 1.01 (1.02) | 0.49 (0.49) | 0.69 (0.70) |
| 2,097,152 | 1.30 (1.42) | 1.33 (1.38) | 1.01 (1.04) | 1.01 (1.03) |
| instructions | 7.07 | 7.03 | 1.72 | 3.82 |
| bytes of code | 94 | 55 | 373 | 159 |

## Heather

```heather
// The dot product of two lists of words.
import std::word;

fn dot(xs, ys: List<u32>, n: u64, p: n.toNat() <= len(xs), q: n.toNat() <= len(ys)) → u64 {
    let mut total = 0;
    for i in n {
        total := total + xs[i].resize(64) * ys[i].resize(64);
    }
    total
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t dot(const uint32_t *xs, const uint32_t *ys, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += (uint64_t)xs[i] * ys[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                    gcc -O2
L1:                                               ·  test rdx,rdx
       ·  mov eax,0x0                             ·  je L2
       ·  mov ecx,0x0                             ·  xor eax,eax
       ·  cmp rax,r8                              ·  xor r8d,r8d
       ·  jae L3                                  ·  nop WORD PTR [rax+rax*1+0x0]
L2:                                        L1:
    1.00  mov esi,DWORD PTR [rdi+rax*4]        1.00  mov ecx,DWORD PTR [rdi+rax*4]
    1.00  mov r9d,DWORD PTR [rdx+rax*4]        1.00  mov r9d,DWORD PTR [rsi+rax*4]
    1.00  add rax,0x1                          1.00  add rax,0x1
    1.00  imul rsi,r9                          1.00  imul rcx,r9
    1.00  add rcx,rsi                          1.00  add r8,rcx
    1.00  cmp rax,r8                           1.00  cmp rdx,rax
    1.00  jb L2                                1.00  jne L1
L3:                                               ·  mov rax,r8
       ·  mov rax,rcx                             ·  ret
       ·  ret                                        nop DWORD PTR [rax+rax*1+0x0]
L4:                                        L2:
       ·  mov eax,0x0                                xor r8d,r8d
       ·  cmp r8,rsi                                 mov rax,r8
       ·  setbe al                                   ret
       ·  mov r10d,0x0                               nop WORD PTR [rax+rax*1+0x0]
       ·  cmp r8,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
a call starts here:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          xchg ax,ax
```

`code` in bench/programs.toml is `f91b1ba28ae04374` for this machine code.
