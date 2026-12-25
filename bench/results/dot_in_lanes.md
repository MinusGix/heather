# dot_in_lanes: a multiplication in the vector registers

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

`dot` with the library's loop over two lists, eight words in a round, and a line of proof. Each half of a register becomes two words of 64 bits, and PMULUDQ multiplies two of them at once. It is twice as fast as the plain loop and as fast as rustc's, which makes nearly the same code. With AVX2 gcc's takes two thirds of the time. **This was written for older machine code, with 3.79 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.73 (0.72–0.73) | 1.01 (0.99–1.03) | 0.52 (0.51–0.52) | 0.73 (0.72–0.73) |
| 65,536 | 0.71 (0.71–0.71) | 1.03 (1.02–1.04) | 0.50 (0.49–0.50) | 0.71 (0.71–0.71) |
| 2,097,152 | 1.01 (0.99–1.09) | 1.51 (1.49–1.61) | 0.96 (0.95–1.01) | 1.03 (0.99–1.17) |
| instructions | 3.54 | 7.03 | 1.97 | 3.82 |
| bytes of code | 361 | 55 | 373 | 159 |

## Heather

```heather
// The dot product of two lists of words, eight of them in a round, in the vector registers.
import std::word;
import std::data::lanes;

// What it stands for.
fn one_by_one(xs, ys: List<u32>, n: u64, p: n.toNat() <= xs.len(), q: n.toNat() <= ys.len()) → u64 {
    let mut total := 0;
    for i in n.toNat() {
        total := total + xs[i].resize(64) * ys[i].resize(64);
    }
    total
}

fn dot_in_lanes(xs, ys: List<u32>, n: u64, p: n.toNat() <= xs.len(), q: n.toNat() <= ys.len()) → u64 {
    Lanes::both_by(8, n.toNat(), by omega, λ a b => a + b, 0, λ x y => x.resize(64) * y.resize(64), xs, ys, 0, p, q, by omega)
}

theorem dot_is_the_loop(
    xs, ys: List<u32>, n: u64, p: n.toNat() <= xs.len(), q: n.toNat() <= ys.len(),
): dot_in_lanes(xs, ys, n, p, q) = one_by_one(xs, ys, n, p, q) {
    flip(Loop::both_in_lanes(8, n.toNat(), by omega, xs, ys, 0, p, q, by omega))
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t dot_in_lanes(const uint32_t *xs, const uint32_t *ys, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += (uint64_t)xs[i] * ys[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
L1:                                                          ·  test rdx,rdx
       ·  cmp r8,0x8                                         ·  je L2
       ·  jb L4                                              ·  xor eax,eax
       ·  lea rax,[r8-0x8]                                   ·  xor r8d,r8d
       ·  mov ecx,0x0                                        ·  nop WORD PTR [rax+rax*1+0x0]
       ·  movq xmm0,rcx                               L1:
       ·  pshufd xmm0,xmm0,0x0                            1.00  mov ecx,DWORD PTR [rdi+rax*4]
       ·  movq xmm1,rcx                                   1.00  mov r9d,DWORD PTR [rsi+rax*4]
       ·  pshufd xmm1,xmm1,0x44                           1.00  add rax,0x1
       ·  mov ecx,0x0                                     1.00  imul rcx,r9
       ·  movdqa xmm2,xmm1                                1.00  add r8,rcx
       ·  movdqa xmm3,xmm1                                1.00  cmp rdx,rax
       ·  movdqa xmm4,xmm1                                1.00  jne L1
       ·  cmp rcx,rax                                        ·  mov rax,r8
       ·  ja L3                                              ·  ret
L2:                                                             nop DWORD PTR [rax+rax*1+0x0]
    0.12  movdqu xmm5,XMMWORD PTR [rdi+rcx*4]         L2:
    0.12  movdqu xmm6,XMMWORD PTR [rdi+rcx*4+0x10]              xor r8d,r8d
    0.12  movdqu xmm7,XMMWORD PTR [rdx+rcx*4]                   mov rax,r8
    0.12  movdqu xmm8,XMMWORD PTR [rdx+rcx*4+0x10]              ret
    0.12  movdqa xmm9,xmm5                                      nop WORD PTR [rax+rax*1+0x0]
    0.12  punpckldq xmm9,xmm0
    0.12  punpckhdq xmm5,xmm0
    0.12  movdqa xmm10,xmm6
    0.12  punpckldq xmm10,xmm0
    0.12  punpckhdq xmm6,xmm0
    0.12  movdqa xmm11,xmm7
    0.12  punpckldq xmm11,xmm0
    0.12  punpckhdq xmm7,xmm0
    0.12  movdqa xmm12,xmm8
    0.12  punpckldq xmm12,xmm0
    0.12  punpckhdq xmm8,xmm0
    0.12  pmuludq xmm9,xmm11
    0.12  pmuludq xmm5,xmm7
    0.12  pmuludq xmm10,xmm12
    0.12  pmuludq xmm6,xmm8
    0.12  paddq xmm1,xmm9
    0.12  paddq xmm3,xmm5
    0.12  paddq xmm2,xmm10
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
       ·  cmp rax,r8
       ·  jae L7
L6:
          mov esi,DWORD PTR [rdi+rax*4]
          mov r9d,DWORD PTR [rdx+rax*4]
          add rax,0x1
          imul rsi,r9
          add rcx,rsi
          cmp rax,r8
          jb L6
L7:
       ·  mov rax,rcx
       ·  ret
L8:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp r8,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
a call starts here:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 3.54 for this machine code.
