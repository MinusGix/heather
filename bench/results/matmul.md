# matmul: three loops, and places that are computed from two counters

2026-12-24 05:18 UTC, commit d72afa70e with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Only the inner loop compiles, and the two around it are in C. The loop is there twice, and each round multiplies twice to find its places. gcc uses vectors even with -O2, since it knows that there are 32 rounds. **This was written for older machine code.**

Cycles for one product: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 3.13 (3.13) | 0.77 (0.77) | 0.31 (0.31) | 0.66 (0.67) |
| instructions | 17.36 | 4.08 | 0.92 | 2.53 |
| bytes of code | 593 | 151 | 131 | 2189 |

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
L1:                                                 ·  push rbp
       ·  sub rsp,0x18                              ·  mov r10,rdx
       ·  mov rax,0x0                               ·  xor r11d,r11d
L2:                                                 ·  lea rbp,[rdx+0x1000]
       ·  cmp rax,0x20                              ·  push rbx
       ·  jae L7                                    ·  mov rbx,rsi
       ·  mov rcx,rax                               ·  mov rsi,rdi
       ·  shl rcx,0x5                        L1:
       ·  mov r9,0x0                                ·  mov rdi,r10
L3:                                                 ·  mov rcx,rbp
    0.03  cmp r9,0x20                               ·  lea r9,[rbx+r11*4]
    0.03  jae L6                                    ·  lea r8,[rsi+0x80]
    0.03  mov r10,0x0                        L2:
    0.03  mov r11,0x0                            0.01  mov rdx,r9
L4:                                              0.01  mov rax,rdi
    1.03  cmp r10,0x20                           0.01  pxor xmm3,xmm3
    1.03  jae L5                             L3:
    1.00  mov QWORD PTR [rsp+0x8],rsi            0.25  movd xmm4,DWORD PTR [rdx]
    1.00  mov rsi,rcx                            0.25  movdqu xmm1,XMMWORD PTR [rax]
    1.00  add rsi,r10                            0.25  sub rax,0xffffffffffffff80
    1.00  mov esi,DWORD PTR [rdx+rsi*4]          0.25  add rdx,0x4
    1.00  mov QWORD PTR [rsp+0x10],r15           0.25  movdqu xmm0,XMMWORD PTR [rax-0x80]
    1.00  mov r15,r10                            0.25  pshufd xmm2,xmm4,0x0
    1.00  shl r15,0x5                            0.25  pmuludq xmm1,xmm2
    1.00  add r15,r9                             0.25  psrlq xmm0,0x20
    1.00  mov r15d,DWORD PTR [r8+r15*4]          0.25  psrlq xmm2,0x20
    1.00  add r10,0x1                            0.25  pmuludq xmm0,xmm2
    1.00  imul esi,r15d                          0.25  pshufd xmm1,xmm1,0x8
    1.00  add r11d,esi                           0.25  pshufd xmm0,xmm0,0x8
    1.00  mov r15,QWORD PTR [rsp+0x10]           0.25  punpckldq xmm1,xmm0
    1.00  mov rsi,QWORD PTR [rsp+0x8]            0.25  paddd xmm3,xmm1
    1.00  jmp L4                                 0.25  cmp rcx,rax
L5:                                              0.25  jne L3
    0.03  mov r10,rcx                            0.01  movups XMMWORD PTR [rsi],xmm3
    0.03  add r10,r9                             0.01  add rsi,0x10
    0.03  mov DWORD PTR [rdi+r10*4],r11d         0.01  add rdi,0x10
    0.03  add r9,0x1                             0.01  add rcx,0x10
    0.03  jmp L3                                 0.01  cmp rsi,r8
L6:                                              0.01  jne L2
       ·  add rax,0x1                               ·  add r11,0x20
       ·  jmp L2                                    ·  cmp r11,0x400
L7:                                                 ·  jne L1
       ·  mov rax,rdi                               ·  pop rbx
       ·  mov rdx,rsi                               ·  pop rbp
       ·  add rsp,0x18                              ·  ret
       ·  ret                                          nop WORD PTR [rax+rax*1+0x0]
L8:
       ·  mov rax,0x3ff
       ·  mov r10,0x0
       ·  cmp rax,rcx
       ·  setb r10b
       ·  mov rax,0x3ff
       ·  mov r11,0x0
       ·  cmp rax,r9
       ·  setb r11b
       ·  and r10d,r11d
       ·  mov rax,0x3ff
       ·  mov r11,0x0
       ·  cmp rax,rsi
       ·  setb r11b
       ·  and r11d,r10d
       ·  mov rax,r11
       ·  ret
L9:
       ·  sub rsp,0x20
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  mov r10,rcx
       ·  shl r10,0x2
       ·  mov r11,0x0
       ·  cmp rax,0x0
       ·  sete r11b
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x0
       ·  cmp r10,0x0
       ·  sete r15b
       ·  or r11d,r15d
       ·  mov r15,rdx
       ·  sub r15,rdi
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,rdi
       ·  sub r14,rdx
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov r13,0x0
       ·  cmp rax,r15
       ·  setbe r13b
       ·  mov r15,0x0
       ·  cmp r10,r14
       ·  setbe r15b
       ·  and r13d,r15d
       ·  or r11d,r13d
       ·  cmp r11b,0x0
       ·  je L11
       ·  mov r10,r9
       ·  shl r10,0x2
       ·  mov r11,0x0
       ·  cmp rax,0x0
       ·  sete r11b
       ·  mov r13,0x0
       ·  cmp r10,0x0
       ·  sete r13b
       ·  or r11d,r13d
       ·  mov r13,r8
       ·  sub r13,rdi
       ·  mov r14,rdi
       ·  sub r14,r8
       ·  mov r15,0x0
       ·  cmp rax,r13
       ·  setbe r15b
       ·  mov r13,0x0
       ·  cmp r10,r14
       ·  setbe r13b
       ·  and r15d,r13d
       ·  or r11d,r15d
       ·  cmp r11b,0x0
       ·  je L10
       ·  mov rax,0x1
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L12
L10:
          mov r10,0x0
          cmp rax,0x0
          sete r10b
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          mov rax,r10
          jmp L12
L11:
          mov r10,0x0
          cmp rax,0x0
          sete r10b
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          mov rax,r10
L12:
       ·  add rsp,0x20
       ·  ret
a call starts here:
       ·  call L9
       ·  cmp eax,0x0
       ·  jne L13
          ud2
L13:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `4dd836861d815156` for this machine code.
