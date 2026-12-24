# matmul: three loops, and places that are computed from two counters

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Only the inner loop compiles, and the two around it are in C. The loop is there twice, and each round multiplies twice to find its places. gcc uses vectors even with -O2, since it knows that there are 32 rounds. **This was written for older machine code.**

Cycles for one product: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 5.07 (5.61) | 0.77 (0.82) | 0.28 (0.32) | 0.63 (0.68) |
| instructions | 23.70 | 4.08 | 0.92 | 2.53 |
| bytes of code | 246 | 151 | 131 | 2189 |

## Heather, `matmul_32` is measured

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
Heather                                      gcc -O2
       ·  sub rsp,0x20                              ·  push rbp
       ·  mov rax,0x0                               ·  mov r10,rdx
L1:                                                 ·  xor r11d,r11d
       ·  cmp rax,0x20                              ·  lea rbp,[rdx+0x1000]
       ·  jae L6                                    ·  push rbx
       ·  mov rcx,rax                               ·  mov rbx,rsi
       ·  add rcx,0x1                               ·  mov rsi,rdi
       ·  mov r9,0x0                         L1:
L2:                                                 ·  mov rdi,r10
    0.03  cmp r9,0x20                               ·  mov rcx,rbp
    0.03  jae L5                                    ·  lea r9,[rbx+r11*4]
    0.03  mov r10,r9                                ·  lea r8,[rsi+0x80]
    0.03  add r10,0x1                        L2:
    0.03  mov r11,0x0                            0.01  mov rdx,r9
    0.03  mov QWORD PTR [rsp],rsi                0.01  mov rax,rdi
    0.03  mov rsi,0x0                            0.01  pxor xmm3,xmm3
L3:                                          L3:
    1.03  cmp r11,0x20                           0.25  movd xmm4,DWORD PTR [rdx]
    1.03  jae L4                                 0.25  movdqu xmm1,XMMWORD PTR [rax]
    1.00  mov QWORD PTR [rsp+0x8],r15            0.25  sub rax,0xffffffffffffff80
    1.00  mov r15,r11                            0.25  add rdx,0x4
    1.00  add r15,0x1                            0.25  movdqu xmm0,XMMWORD PTR [rax-0x80]
    1.00  mov QWORD PTR [rsp+0x10],r14           0.25  pshufd xmm2,xmm4,0x0
    1.00  mov r14,0x20                           0.25  pmuludq xmm1,xmm2
    1.00  mov QWORD PTR [rsp+0x18],r13           0.25  psrlq xmm0,0x20
    1.00  mov r13,rax                            0.25  psrlq xmm2,0x20
    1.00  imul r13,r14                           0.25  pmuludq xmm0,xmm2
    1.00  add r13,r11                            0.25  pshufd xmm1,xmm1,0x8
    1.00  mov r13d,DWORD PTR [rdx+r13*4]         0.25  pshufd xmm0,xmm0,0x8
    1.00  mov r14,0x20                           0.25  punpckldq xmm1,xmm0
    1.00  imul r11,r14                           0.25  paddd xmm3,xmm1
    1.00  add r11,r9                             0.25  cmp rcx,rax
    1.00  mov r11d,DWORD PTR [r8+r11*4]          0.25  jne L3
    1.00  imul r13d,r11d                         0.01  movups XMMWORD PTR [rsi],xmm3
    1.00  add esi,r13d                           0.01  add rsi,0x10
    1.00  mov r11,r15                            0.01  add rdi,0x10
    1.00  mov r13,QWORD PTR [rsp+0x18]           0.01  add rcx,0x10
    1.00  mov r14,QWORD PTR [rsp+0x10]           0.01  cmp rsi,r8
    1.00  mov r15,QWORD PTR [rsp+0x8]            0.01  jne L2
    1.00  jmp L3                                    ·  add r11,0x20
L4:                                                 ·  cmp r11,0x400
    0.03  mov r11,rsi                               ·  jne L1
    0.03  mov rsi,QWORD PTR [rsp]                   ·  pop rbx
    0.03  mov QWORD PTR [rsp+0x8],rsi               ·  pop rbp
    0.03  mov rsi,0x20                              ·  ret
    0.03  mov QWORD PTR [rsp+0x10],r15                 nop WORD PTR [rax+rax*1+0x0]
    0.03  mov r15,rax
    0.03  imul r15,rsi
    0.03  add r15,r9
    0.03  mov DWORD PTR [rdi+r15*4],r11d
    0.03  mov r9,r10
    0.03  mov r15,QWORD PTR [rsp+0x10]
    0.03  mov rsi,QWORD PTR [rsp+0x8]
    0.03  jmp L2
L5:
       ·  mov rax,rcx
       ·  jmp L1
L6:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x20
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `e36499a5cfc0d13c` for this machine code.
