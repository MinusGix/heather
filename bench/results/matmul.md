# matmul: three loops, and places that are computed from two counters

2026-12-24 04:34 UTC, commit 6d037cb67  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each round multiplies by 32 twice to find its places, and three registers go to the stack and back. gcc uses vectors even with -O2, since it knows that there are 32 rounds.

Cycles for one product: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 4.22 (4.51) | 0.78 (0.90) | 0.30 (0.31) | 0.65 (0.67) |
| instructions | 23.70 | 4.08 | 0.92 | 2.53 |
| bytes of code | 745 | 151 | 131 | 2189 |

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
Heather                                     gcc -O2
       ·  call 40225f <matmul_32+0x15f>            ·  push rbp
       ·  cmp eax,0x0                              ·  mov r10,rdx
       ·  jne L1                                   ·  xor r11d,r11d
          ud2                                      ·  lea rbp,[rdx+0x1000]
L1:                                                ·  push rbx
       ·  call 402216 <matmul_32+0x116>            ·  mov rbx,rsi
       ·  cmp eax,0x0                              ·  mov rsi,rdi
       ·  jne L2                            L1:
          ud2                                      ·  mov rdi,r10
L2:                                                ·  mov rcx,rbp
       ·  sub rsp,0x20                             ·  lea r9,[rbx+r11*4]
       ·  mov rax,0x0                              ·  lea r8,[rsi+0x80]
L3:                                         L2:
       ·  cmp rax,0x20                          0.01  mov rdx,r9
       ·  jae L8                                0.01  mov rax,rdi
       ·  mov rcx,rax                           0.01  pxor xmm3,xmm3
       ·  add rcx,0x1                       L3:
       ·  mov r9,0x0                            0.25  movd xmm4,DWORD PTR [rdx]
L4:                                             0.25  movdqu xmm1,XMMWORD PTR [rax]
    0.03  cmp r9,0x20                           0.25  sub rax,0xffffffffffffff80
    0.03  jae L7                                0.25  add rdx,0x4
    0.03  mov r10,r9                            0.25  movdqu xmm0,XMMWORD PTR [rax-0x80]
    0.03  add r10,0x1                           0.25  pshufd xmm2,xmm4,0x0
    0.03  mov r11,0x0                           0.25  pmuludq xmm1,xmm2
    0.03  mov QWORD PTR [rsp],rsi               0.25  psrlq xmm0,0x20
    0.03  mov rsi,0x0                           0.25  psrlq xmm2,0x20
L5:                                             0.25  pmuludq xmm0,xmm2
    1.03  cmp r11,0x20                          0.25  pshufd xmm1,xmm1,0x8
    1.03  jae L6                                0.25  pshufd xmm0,xmm0,0x8
    1.00  mov QWORD PTR [rsp+0x8],r15           0.25  punpckldq xmm1,xmm0
    1.00  mov r15,r11                           0.25  paddd xmm3,xmm1
    1.00  add r15,0x1                           0.25  cmp rcx,rax
    1.00  mov QWORD PTR [rsp+0x10],r14          0.25  jne L3
    1.00  mov r14,0x20                          0.01  movups XMMWORD PTR [rsi],xmm3
    1.00  mov QWORD PTR [rsp+0x18],r13          0.01  add rsi,0x10
    1.00  mov r13,rax                           0.01  add rdi,0x10
    1.00  imul r13,r14                          0.01  add rcx,0x10
    1.00  add r13,r11                           0.01  cmp rsi,r8
    1.00  mov r13d,DWORD PTR [rdx+r13*4]        0.01  jne L2
    1.00  mov r14,0x20                             ·  add r11,0x20
    1.00  imul r11,r14                             ·  cmp r11,0x400
    1.00  add r11,r9                               ·  jne L1
    1.00  mov r11d,DWORD PTR [r8+r11*4]            ·  pop rbx
    1.00  imul r13d,r11d                           ·  pop rbp
    1.00  add esi,r13d                             ·  ret
    1.00  mov r11,r15                                 nop WORD PTR [rax+rax*1+0x0]
    1.00  mov r13,QWORD PTR [rsp+0x18]
    1.00  mov r14,QWORD PTR [rsp+0x10]
    1.00  mov r15,QWORD PTR [rsp+0x8]
    1.00  jmp L5
L6:
    0.03  mov r11,rsi
    0.03  mov rsi,QWORD PTR [rsp]
    0.03  mov QWORD PTR [rsp+0x8],rsi
    0.03  mov rsi,0x20
    0.03  mov QWORD PTR [rsp+0x10],r15
    0.03  mov r15,rax
    0.03  imul r15,rsi
    0.03  add r15,r9
    0.03  mov DWORD PTR [rdi+r15*4],r11d
    0.03  mov r9,r10
    0.03  mov r15,QWORD PTR [rsp+0x10]
    0.03  mov rsi,QWORD PTR [rsp+0x8]
    0.03  jmp L4
L7:
       ·  mov rax,rcx
       ·  jmp L3
L8:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x20
       ·  ret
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
       ·  sub rsp,0x20
       ·  mov rax,0x4
       ·  mov r10,rsi
       ·  imul r10,rax
       ·  mov rax,0x4
       ·  mov r11,rcx
       ·  imul r11,rax
       ·  mov rax,0x0
       ·  cmp r10,0x0
       ·  sete al
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x0
       ·  cmp r11,0x0
       ·  sete r15b
       ·  or eax,r15d
       ·  mov r15,rdx
       ·  sub r15,rdi
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,rdi
       ·  sub r14,rdx
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov r13,0x0
       ·  cmp r10,r15
       ·  setbe r13b
       ·  mov r10,0x0
       ·  cmp r11,r14
       ·  setbe r10b
       ·  and r13d,r10d
       ·  or eax,r13d
       ·  mov QWORD PTR [rsp],r8
       ·  mov r10,rsi
       ·  mov r11,rdi
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp+0x8],r9
       ·  cmp al,0x0
       ·  je L9
       ·  mov rax,rdi
       ·  mov rdi,r11
       ·  mov r11,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp],r15
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  jmp L10
L9:
          mov rsi,r10
          mov r8,QWORD PTR [rsp]
          mov r9,QWORD PTR [rsp+0x8]
          jmp L12
L10:
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x4
       ·  imul rsi,r15
       ·  mov r15,0x4
       ·  imul r9,r15
       ·  mov r15,0x0
       ·  cmp rsi,0x0
       ·  sete r15b
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,0x0
       ·  cmp r9,0x0
       ·  sete r14b
       ·  or r15d,r14d
       ·  mov r14,r8
       ·  sub r14,rdi
       ·  sub rdi,r8
       ·  mov r8,0x0
       ·  cmp rsi,r14
       ·  setbe r8b
       ·  mov rsi,0x0
       ·  cmp r9,rdi
       ·  setbe sil
       ·  and r8d,esi
       ·  or r15d,r8d
       ·  mov rsi,r15
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  cmp sil,0x0
       ·  jne L11
          mov rdi,rax
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov rax,rsi
          mov rsi,r10
          jmp L12
L11:
       ·  mov rsi,0x1
       ·  mov rdi,rax
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov rax,rsi
       ·  mov rsi,r10
L12:
       ·  add rsp,0x20
       ·  ret
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `78843e2cac679fb3` for this machine code.
