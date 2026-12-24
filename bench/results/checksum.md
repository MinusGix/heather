# checksum: what do the vector registers bring?

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The sum again, with the library's loop for `Lanes<u32, 16>`: 16 words in a round, in four vector registers. The program and its proof are a line each. gcc and rustc have the plain loop: gcc makes no vectors for it at `-O2`, and rustc takes 8 words in a round at `-O`.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.13 (0.13–0.14) | 0.99 (0.97–1.02) | 0.15 (0.15–0.15) | 0.17 (0.17–0.17) |
| 131,072 | 0.17 (0.16–0.17) | 0.98 (0.96–1.00) | 0.12 (0.09–0.13) | 0.17 (0.16–0.17) |
| 4,194,304 | 0.51 (0.50–0.52) | 1.10 (1.10–1.12) | 0.50 (0.47–0.53) | 0.52 (0.46–0.54) |
| instructions | 0.81 | 4.02 | 0.61 | 0.95 |
| bytes of code | 244 | 35 | 246 | 116 |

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
fn checksum(xs: List<u32>, fits: Fits<u64>(len(xs))) → u32 { Lanes::each_by(16, by omega, λ a b => a + b, 0, λ x => x, xs, 0, fits) }

theorem checksum_is_the_loop(xs: List<u32>, fits: Fits<u64>(len(xs))): checksum(xs, fits) = one_by_one(xs) { flip(Loop::each_in_lanes(16, by omega, xs, 0, fits)) }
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
          int3                                               ·  test rsi,rsi
          int3                                               ·  je L2
          int3                                               ·  lea rdx,[rdi+rsi*4]
          int3                                               ·  xor eax,eax
          int3                                               ·  nop DWORD PTR [rax+rax*1+0x0]
          int3                                        L1:
          int3                                            1.00  add eax,DWORD PTR [rdi]
          int3                                            1.00  add rdi,0x4
          int3                                            1.00  cmp rdi,rdx
L1:                                                       1.00  jne L1
       ·  cmp rsi,0x10                                       ·  ret
       ·  jb L4                                                 nop DWORD PTR [rax+0x0]
       ·  lea rax,[rsi-0x10]                          L2:
       ·  mov ecx,0x0                                           xor eax,eax
       ·  movq xmm0,rcx                                         ret
       ·  pshufd xmm0,xmm0,0x0                                  cs nop WORD PTR [rax+rax*1+0x0]
       ·  mov ecx,0x0                                           nop DWORD PTR [rax]
       ·  movdqa xmm1,xmm0
       ·  movdqa xmm2,xmm0
       ·  movdqa xmm3,xmm0
       ·  cmp rcx,rax
       ·  ja L3
L2:
    0.06  movdqu xmm4,XMMWORD PTR [rdi+rcx*4]
    0.06  movdqu xmm5,XMMWORD PTR [rdi+rcx*4+0x10]
    0.06  movdqu xmm6,XMMWORD PTR [rdi+rcx*4+0x20]
    0.06  movdqu xmm7,XMMWORD PTR [rdi+rcx*4+0x30]
    0.06  paddd xmm0,xmm4
    0.06  paddd xmm2,xmm5
    0.06  paddd xmm1,xmm6
    0.06  paddd xmm3,xmm7
    0.06  add rcx,0x10
    0.06  cmp rcx,rax
    0.06  jbe L2
L3:
       ·  mov rax,rcx
       ·  jmp L5
L4:
          mov eax,0x0
          movq xmm0,rax
          pshufd xmm0,xmm0,0x0
          mov eax,0x0
          movdqa xmm1,xmm0
          movdqa xmm2,xmm0
          movdqa xmm3,xmm0
L5:
       ·  paddd xmm0,xmm1
       ·  paddd xmm2,xmm3
       ·  paddd xmm0,xmm2
       ·  pshufd xmm1,xmm0,0xee
       ·  paddd xmm0,xmm1
       ·  pshufd xmm1,xmm0,0x55
       ·  paddd xmm0,xmm1
       ·  movq rcx,xmm0
       ·  cmp rax,rsi
       ·  jae L7
L6:
          mov edx,DWORD PTR [rdi+rax*4]
          add rax,0x1
          add ecx,edx
          cmp rax,rsi
          jb L6
L7:
       ·  mov rax,rcx
       ·  ret
L8:
       ·  mov eax,0x1
       ·  ret
a call starts here:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 0.81 for this machine code.
