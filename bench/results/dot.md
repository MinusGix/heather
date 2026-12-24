# dot: two lists in step, and a multiplication

2026-12-24 04:50 UTC, commit 23cbfd8b1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice, and each round copies the index and clears two words that are clear already. With both repaired it takes 1.07 cycles.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 3.67 (3.73) | 0.96 (1.01) | 0.50 (0.52) | 0.68 (0.73) |
| 65,536 | 4.30 (4.54) | 1.01 (1.11) | 0.49 (0.51) | 0.68 (0.94) |
| 2,097,152 | 5.49 (6.76) | 1.32 (1.75) | 1.02 (1.09) | 1.22 (1.89) |
| instructions | 24.08 | 7.03 | 1.72 | 3.82 |
| bytes of code | 165 | 55 | 373 | 159 |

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
Heather                                      gcc -O2
L1:                                                 ·  test rdx,rdx
       ·  mov rax,0x0                               ·  je L2
       ·  mov rcx,0x0                               ·  xor eax,eax
L2:                                                 ·  xor r8d,r8d
    1.00  cmp rax,r8                                ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  jae L3                             L1:
    1.00  mov rsi,rax                            1.00  mov ecx,DWORD PTR [rdi+rax*4]
    1.00  add rsi,0x1                            1.00  mov r9d,DWORD PTR [rsi+rax*4]
    1.00  mov r9d,DWORD PTR [rdi+rax*4]          1.00  add rax,0x1
    1.00  mov r9d,r9d                            1.00  imul rcx,r9
    1.00  mov eax,DWORD PTR [rdx+rax*4]          1.00  add r8,rcx
    1.00  mov eax,eax                            1.00  cmp rdx,rax
    1.00  imul r9,rax                            1.00  jne L1
    1.00  add rcx,r9                                ·  mov rax,r8
    1.00  mov rax,rsi                               ·  ret
    1.00  jmp L2                                       nop DWORD PTR [rax+rax*1+0x0]
L3:                                          L2:
       ·  mov rax,0x0                                  xor r8d,r8d
       ·  mov rcx,0x0                                  mov rax,r8
L4:                                                    ret
    1.00  cmp rax,r8                                   nop WORD PTR [rax+rax*1+0x0]
    1.00  jae L5
    1.00  mov rsi,rax
    1.00  add rsi,0x1
    1.00  mov r9d,DWORD PTR [rdi+rax*4]
    1.00  mov r9d,r9d
    1.00  mov eax,DWORD PTR [rdx+rax*4]
    1.00  mov eax,eax
    1.00  imul r9,rax
    1.00  add rcx,r9
    1.00  mov rax,rsi
    1.00  jmp L4
L5:
       ·  mov rax,rcx
       ·  ret
L6:
       ·  mov rax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10,0x0
       ·  cmp r8,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
a call starts here:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`code` in bench/programs.toml is `b3bb6216be8d41f6` for this machine code.
