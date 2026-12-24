# checksum: what do the vector registers bring?

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers. The program and its proof are a line each. gcc and rustc have the plain loop: gcc makes no vectors for it at `-O2`, and rustc takes 8 words in a round at `-O`. **This was written for older machine code, with 1.05 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.16 (0.15–0.16) | 1.02 (1.01–1.02) | 0.15 (0.15–0.15) | 0.17 (0.16–0.18) |
| 131,072 | 0.17 (0.16–0.17) | 1.00 (0.99–1.00) | 0.13 (0.12–0.13) | 0.17 (0.17–0.17) |
| 4,194,304 | 0.51 (0.46–0.55) | 1.22 (1.19–1.23) | 0.49 (0.46–0.52) | 0.54 (0.48–0.56) |
| instructions | 0.99 | 4.02 | 0.61 | 0.95 |
| bytes of code | 196 | 35 | 246 | 116 |

## Heather

```heather
// Add up a list of words, where the total is a word like them: sixteen of them in a round, in the vector registers.
import std::word;
import std::data::lanes;

// What it stands for.
fn one_by_one(xs: List<u32>) → u32 {
    let mut total = 0;
    for x in xs {
        total := total + x;
    }
    total
}

// Sixteen totals side by side, and then what is left one by one. The library has this loop, for every operation that
// may take its words in any order.
fn checksum(xs: List<u32>, fits: len(xs) < 2 ^ 64) → u32 { Lanes::each_by(16, by omega, λ a b => a + b, 0, λ x => x, xs, 0, fits) }

theorem checksum_is_the_loop(xs: List<u32>, fits: len(xs) < 2 ^ 64): checksum(xs, fits) = one_by_one(xs) { flip(Loop::each_in_lanes(16, by omega, xs, 0, fits)) }
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint32_t checksum(const uint32_t *xs, size_t n) {
    uint32_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
L1:                                                          ·  test rsi,rsi
       ·  mov eax,0x0                                        ·  je L2
       ·  movq xmm0,rax                                      ·  lea rdx,[rdi+rsi*4]
       ·  pshufd xmm0,xmm0,0x0                               ·  xor eax,eax
       ·  mov eax,0x0                                        ·  nop DWORD PTR [rax+rax*1+0x0]
       ·  movdqa xmm1,xmm0                            L1:
       ·  movdqa xmm2,xmm0                                1.00  add eax,DWORD PTR [rdi]
       ·  movdqa xmm3,xmm0                                1.00  add rdi,0x4
       ·  cmp rsi,0x10                                    1.00  cmp rdi,rdx
       ·  jb L3                                           1.00  jne L1
L2:                                                          ·  ret
    0.07  lea rcx,[rsi-0x10]                                    nop DWORD PTR [rax+0x0]
    0.07  cmp rax,rcx                                 L2:
    0.07  ja L3                                                 xor eax,eax
    0.06  movdqu xmm4,XMMWORD PTR [rdi+rax*4]                   ret
    0.06  movdqu xmm5,XMMWORD PTR [rdi+rax*4+0x10]              cs nop WORD PTR [rax+rax*1+0x0]
    0.06  movdqu xmm6,XMMWORD PTR [rdi+rax*4+0x20]              nop DWORD PTR [rax]
    0.06  movdqu xmm7,XMMWORD PTR [rdi+rax*4+0x30]
    0.06  paddd xmm0,xmm4
    0.06  paddd xmm2,xmm5
    0.06  paddd xmm1,xmm6
    0.06  paddd xmm3,xmm7
    0.06  add rax,0x10
    0.06  cmp rsi,0x10
    0.06  jae L2
L3:
       ·  paddd xmm0,xmm1
       ·  paddd xmm2,xmm3
       ·  paddd xmm0,xmm2
       ·  pshufd xmm1,xmm0,0xee
       ·  paddd xmm0,xmm1
       ·  pshufd xmm1,xmm0,0x55
       ·  paddd xmm0,xmm1
       ·  movq rcx,xmm0
       ·  cmp rax,rsi
       ·  jae L5
L4:
          mov edx,DWORD PTR [rdi+rax*4]
          add rax,0x1
          add ecx,edx
          cmp rax,rsi
          jb L4
L5:
       ·  mov rax,rcx
       ·  ret
L6:
       ·  mov eax,0x1
       ·  ret
a call starts here:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 0.99 for this machine code.
