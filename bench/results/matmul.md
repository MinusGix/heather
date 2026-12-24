# matmul: three loops, and places that are computed from two counters

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Only the inner loop compiles, and the two around it are in C. The loop is there twice, and each round multiplies twice to find its places. gcc uses vectors even with -O2, since it knows that there are 32 rounds.

Cycles for one product: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 5.37 (5.88) | 0.69 (0.76) | 0.23 (0.24) | 0.63 (0.67) |
| instructions | 34.31 | 4.08 | 0.92 | 2.53 |
| bytes of code | 172 | 151 | 131 | 2189 |

The compiler refuses `matmul_32`:

```
a loop needs a buffer as it was before it changed, or no plan for the registers passed its test
```

## Heather, `row_by_column` is measured

```heather
// The product of two matrices of words, row by row.
import std::word;
import std::data::list::buffer;

// Matrices of 32 rows and 32 columns.
fn matmul_32(to, a, b: List<u32>, room: 1024 <= len(to), p: 1024 <= len(a), q: 1024 <= len(b)) → List<u32> {
    let mut out = Buffer::mk(to, room);
    for i in (32: u64) {
        for j in (32: u64) {
            let mut total = 0;
            for k in (32: u64) {
                total := total + a[i * 32 + k] * b[k * 32 + j];
            }
            out[i * 32 + j] := total;
        }
    }
    out.items
}

// One entry of the product.
fn row_by_column(a, b: List<u32>, i, j: u64, p: 1024 <= len(a), q: 1024 <= len(b), low: i < 32, left: j < 32) → u32 {
    let mut total = 0;
    for k in (32: u64) {
        total := total + a[i * 32 + k] * b[k * 32 + j];
    }
    total
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* Matrices of 32 rows and 32 columns. */
void matmul_32(uint32_t *restrict to, const uint32_t *a, const uint32_t *b) {
    for (size_t i = 0; i < 32; i++) {
        for (size_t j = 0; j < 32; j++) {
            uint32_t total = 0;
            for (size_t k = 0; k < 32; k++) total += a[i * 32 + k] * b[k * 32 + j];
            to[i * 32 + j] = total;
        }
    }
}
```

## Machine code

In front of each instruction is how often it runs for one product. A dot stands for a few times in all, and nothing for never.

```
Heather                                     gcc -O2
    0.03  mov rax,0x0                              ·  push rbp
    0.03  mov rcx,0x0                              ·  mov r10,rdx
L1:                                                ·  xor r11d,r11d
    1.03  cmp rax,0x20                             ·  lea rbp,[rdx+0x1000]
    1.03  jae L2                                   ·  push rbx
    1.00  mov rsi,rax                              ·  mov rbx,rsi
    1.00  add rsi,0x1                              ·  mov rsi,rdi
    1.00  mov r10,0x20                      L1:
    1.00  mov r11,r8                               ·  mov rdi,r10
    1.00  imul r11,r10                             ·  mov rcx,rbp
    1.00  add r11,rax                              ·  lea r9,[rbx+r11*4]
    1.00  mov r10d,DWORD PTR [rdi+r11*4]           ·  lea r8,[rsi+0x80]
    1.00  mov r11,0x20                      L2:
    1.00  imul rax,r11                          0.01  mov rdx,r9
    1.00  add rax,r9                            0.01  mov rax,rdi
    1.00  mov eax,DWORD PTR [rdx+rax*4]         0.01  pxor xmm3,xmm3
    1.00  imul r10d,eax                     L3:
    1.00  add ecx,r10d                          0.25  movd xmm4,DWORD PTR [rdx]
    1.00  mov rax,rsi                           0.25  movdqu xmm1,XMMWORD PTR [rax]
    1.00  jmp L1                                0.25  sub rax,0xffffffffffffff80
L2:                                             0.25  add rdx,0x4
    0.03  mov rax,0x0                           0.25  movdqu xmm0,XMMWORD PTR [rax-0x80]
    0.03  mov rcx,0x0                           0.25  pshufd xmm2,xmm4,0x0
L3:                                             0.25  pmuludq xmm1,xmm2
    1.03  cmp rax,0x20                          0.25  psrlq xmm0,0x20
    1.03  jae L4                                0.25  psrlq xmm2,0x20
    1.00  mov rsi,rax                           0.25  pmuludq xmm0,xmm2
    1.00  add rsi,0x1                           0.25  pshufd xmm1,xmm1,0x8
    1.00  mov r10,0x20                          0.25  pshufd xmm0,xmm0,0x8
    1.00  mov r11,r8                            0.25  punpckldq xmm1,xmm0
    1.00  imul r11,r10                          0.25  paddd xmm3,xmm1
    1.00  add r11,rax                           0.25  cmp rcx,rax
    1.00  mov r10d,DWORD PTR [rdi+r11*4]        0.25  jne L3
    1.00  mov r11,0x20                          0.01  movups XMMWORD PTR [rsi],xmm3
    1.00  imul rax,r11                          0.01  add rsi,0x10
    1.00  add rax,r9                            0.01  add rdi,0x10
    1.00  mov eax,DWORD PTR [rdx+rax*4]         0.01  add rcx,0x10
    1.00  imul r10d,eax                         0.01  cmp rsi,r8
    1.00  add ecx,r10d                          0.01  jne L2
    1.00  mov rax,rsi                              ·  add r11,0x20
    1.00  jmp L3                                   ·  cmp r11,0x400
L4:                                                ·  jne L1
    0.03  mov rax,rcx                              ·  pop rbx
    0.03  ret                                      ·  pop rbp
          nop DWORD PTR [rax+0x0]                  ·  ret
                                                      nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `4ec04673b4566642` for this machine code.
