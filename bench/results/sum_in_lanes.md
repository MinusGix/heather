# sum_in_lanes: words that get longer on the way

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

`sum` with the library's loop for `Lanes<u64, 8>`, in a line, and a line of proof. Eight words are read in a round, and each half of a register becomes two words of 64 bits. gcc and rustc have the plain loop: rustc makes nearly the same code from it, gcc does so at `-O3`. With AVX2 gcc's is a tenth faster. A round tests again whether there are eight words at all, which is 2 of its 19 instructions. **This was written for older machine code, with 2.38 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.37 (0.36–0.37) | 1.02 (0.95–1.02) | 0.38 (0.35–0.39) | 0.37 (0.29–0.38) |
| 131,072 | 0.35 (0.35–0.36) | 0.99 (0.95–1.00) | 0.36 (0.34–0.37) | 0.35 (0.34–0.35) |
| 4,194,304 | 0.54 (0.50–0.54) | 1.06 (1.00–1.09) | 0.50 (0.43–0.54) | 0.58 (0.56–0.67) |
| instructions | 2.01 | 5.02 | 1.23 | 2.32 |
| bytes of code | 268 | 35 | 297 | 119 |

## Heather

```heather
// Add up a list of words of 32 bits in a total of 64, eight of them in a round, in the vector registers.
import std::word;
import std::data::lanes;

// What it stands for.
fn one_by_one(xs: List<u32>) → u64 {
    let mut total = 0;
    for x in xs {
        total := total + x.resize(64);
    }
    total
}

fn sum_in_lanes(xs: List<u32>, fits: len(xs) < 2 ^ 64) → u64 { Lanes::each_by(8, by omega, λ a b => a + b, 0, λ x => x.resize(64), xs, 0, fits) }

theorem sum_is_the_loop(xs: List<u32>, fits: len(xs) < 2 ^ 64): sum_in_lanes(xs, fits) = one_by_one(xs) { flip(Loop::each_in_lanes(8, by omega, xs, 0, fits)) }
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t sum_in_lanes(const uint32_t *xs, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
L1:                                                          ·  test rsi,rsi
       ·  cmp rsi,0x8                                        ·  je L2
       ·  jb L4                                              ·  lea rcx,[rdi+rsi*4]
       ·  lea rax,[rsi-0x8]                                  ·  xor eax,eax
       ·  mov ecx,0x0                                        ·  nop DWORD PTR [rax+rax*1+0x0]
       ·  movq xmm0,rcx                               L1:
       ·  pshufd xmm0,xmm0,0x0                            1.00  mov edx,DWORD PTR [rdi]
       ·  movq xmm1,rcx                                   1.00  add rdi,0x4
       ·  pshufd xmm1,xmm1,0x44                           1.00  add rax,rdx
       ·  mov ecx,0x0                                     1.00  cmp rdi,rcx
       ·  movdqa xmm2,xmm1                                1.00  jne L1
       ·  movdqa xmm3,xmm1                                   ·  ret
       ·  movdqa xmm4,xmm1                                      nop
       ·  cmp rcx,rax                                 L2:
       ·  ja L3                                                 xor eax,eax
L2:                                                             ret
    0.12  movdqu xmm5,XMMWORD PTR [rdi+rcx*4]                   cs nop WORD PTR [rax+rax*1+0x0]
    0.12  movdqu xmm6,XMMWORD PTR [rdi+rcx*4+0x10]              nop DWORD PTR [rax]
    0.12  movdqa xmm7,xmm5
    0.12  punpckldq xmm7,xmm0
    0.12  punpckhdq xmm5,xmm0
    0.12  movdqa xmm8,xmm6
    0.12  punpckldq xmm8,xmm0
    0.12  punpckhdq xmm6,xmm0
    0.12  paddq xmm1,xmm7
    0.12  paddq xmm3,xmm5
    0.12  paddq xmm2,xmm8
    0.12  paddq xmm4,xmm6
    0.12  add rcx,0x8
    0.12  cmp rcx,rax
    0.12  jbe L2
L3:
       ·  movdqa xmm0,xmm1
       ·  movdqa xmm1,xmm2
       ·  movdqa xmm2,xmm3
       ·  movdqa xmm3,xmm4
       ·  mov rax,rcx
       ·  jmp L5
L4:
          mov eax,0x0
          movq xmm0,rax
          pshufd xmm0,xmm0,0x44
          mov eax,0x0
          movdqa xmm1,xmm0
          movdqa xmm2,xmm0
          movdqa xmm3,xmm0
L5:
       ·  paddq xmm0,xmm1
       ·  paddq xmm2,xmm3
       ·  paddq xmm0,xmm2
       ·  pshufd xmm1,xmm0,0xee
       ·  paddq xmm0,xmm1
       ·  movq rcx,xmm0
       ·  cmp rax,rsi
       ·  jae L7
L6:
          mov edx,DWORD PTR [rdi+rax*4]
          add rax,0x1
          add rcx,rdx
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
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 2.01 for this machine code.
