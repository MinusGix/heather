# dot: two lists in step, and a multiplication

2026-12-24 03:54 UTC, commit 5882ac112  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each round copies the index twice and clears two words that are clear already, 12 instructions for gcc's 7.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.90 (1.92) | 0.93 (1.17) | 0.42 (0.52) | 0.71 (0.73) |
| 65,536 | 1.89 (2.09) | 1.02 (1.45) | 0.42 (0.49) | 0.70 (0.80) |
| 2,097,152 | 2.12 (2.64) | 1.50 (2.08) | 1.00 (1.41) | 1.15 (1.80) |
| instructions | 12.07 | 7.03 | 1.97 | 3.82 |
| bytes of code | 108 | 55 | 373 | 159 |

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
       ·  call 40214d <dot+0x4d>                  ·  test rdx,rdx
       ·  cmp eax,0x0                             ·  je L2
       ·  jne L1                                  ·  xor eax,eax
          ud2                                     ·  xor r8d,r8d
L1:                                               ·  nop WORD PTR [rax+rax*1+0x0]
       ·  mov rax,0x0                      L1:
       ·  mov rcx,0x0                          1.00  mov ecx,DWORD PTR [rdi+rax*4]
L2:                                            1.00  mov r9d,DWORD PTR [rsi+rax*4]
    1.00  cmp rax,r8                           1.00  add rax,0x1
    1.00  jae L3                               1.00  imul rcx,r9
    1.00  mov rsi,rax                          1.00  add r8,rcx
    1.00  add rsi,0x1                          1.00  cmp rdx,rax
    1.00  mov r9d,DWORD PTR [rdi+rax*4]        1.00  jne L1
    1.00  mov r9d,r9d                             ·  mov rax,r8
    1.00  mov eax,DWORD PTR [rdx+rax*4]           ·  ret
    1.00  mov eax,eax                                nop DWORD PTR [rax+rax*1+0x0]
    1.00  imul r9,rax                      L2:
    1.00  add rcx,r9                                 xor r8d,r8d
    1.00  mov rax,rsi                                mov rax,r8
    1.00  jmp L2                                     ret
L3:                                                  nop WORD PTR [rax+rax*1+0x0]
       ·  mov rax,rcx
       ·  ret
       ·  mov rax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10,0x0
       ·  cmp r8,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `db948bae0009f568` for this machine code.
