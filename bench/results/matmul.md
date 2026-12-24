# matmul: three loops, and places that are computed from two counters

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

All three loops are ours. The place in the column is stepped, and the place in the row is added up again in each round, since the loop keeps its counter: ten instructions for a product. gcc and Rust use vectors here even with -O2 and -O, since they know that there are 32 rounds. **This was written for older machine code, with 10.35 instructions.**

Cycles for one product: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 1.78 (1.36–2.34) | 0.82 (0.79–0.88) | 0.23 (0.20–0.32) | 0.66 (0.65–0.68) |
| instructions | 9.32 | 4.08 | 0.92 | 2.53 |
| bytes of code | 570 | 151 | 131 | 2189 |

## Heather, `matmul_32` is measured

```heather
// The product of two matrices of words, row by row, and that it is the product of mathematics.
import std::word;
import std::data::list::buffer;
import std::data::bitvec::loop_rule;
import std::data::bitvec::ring;
import std::linear::rows;

// Matrices of 32 rows and 32 columns.
fn matmul_32(to, a, b: Rows<u32, 32, 32>) → Rows<u32, 32, 32> {
    have p: 1024 <= len(a.items) := a.full;
    have q: 1024 <= len(b.items) := b.full;
    let mut out: Buffer<u32, 1024> := Buffer::mk(to.items, to.full);
    for i in (32: u64) {
        for j in (32: u64) {
            let mut total = 0;
            for k in (32: u64) {
                total := total + a.items[i * 32 + k] * b.items[k * 32 + j];
            }
            out[i * 32 + j] := total;
        }
    }
    Rows { items: out.items, full: out.room }
}

theorem place_32(i, j: u64, low: i < 32, left: j < 32): (i * 32 + j).toNat() = i.toNat() * 32 + j.toNat() {
    // workaround: [[omega-forgets-products-of-its-numbers]]. With 992 in sight, `omega` sees that nothing wraps.
    have small: i.toNat() * 32 <= 992 := by omega;
    by omega
}

// The inner loop adds up one entry of the product.
theorem matmul_32::entry(a, b: Rows<u32, 32, 32>, i, j: u64, low: i < 32, left: j < 32):
    Loop::run(matmul_32::loop3(a, b, a.full, b.full, i, low, j, left), (0, 0)) = (a.matrix() * b.matrix()).entry(i.toNat(), j.toNat())
{
    Loop::word_rule(matmul_32::loop3(a, b, a.full, b.full, i, low, j, left), Refl(), λ n total => total = ∑ k < n, a.matrix().entry(i.toNat(), k) * b.matrix().entry(k, j.toNat()), λ k total inside before => {
        rw(before, a.item_is_entry((i * 32 + k).toNat(), i.toNat(), k.toNat(), place_32(i, k, low, inside)), b.item_is_entry((k * 32 + j).toNat(), k.toNat(), j.toNat(), place_32(k, j, inside, left)));
        Refl()
    }, 0, Refl())
}

// What the program computes, for the ring of the 32-bit words.
theorem matmul_32::right(to, a, b: Rows<u32, 32, 32>): matmul_32(to, a, b).matrix() ≈ a.matrix() * b.matrix() {
    have filled := Rows::fill_rule(matmul_32::loop(a, b, a.full, b.full), Refl(), a.matrix() * b.matrix(), place_32, matmul_32::entry(a, b), Buffer::mk(to.items, to.full));
    filled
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
L1:                                                ·  push rbp
       ·  sub rsp,0x18                             ·  mov r10,rdx
       ·  mov eax,0x0                              ·  xor r11d,r11d
       ·  mov QWORD PTR [rsp],r13                  ·  lea rbp,[rdx+0x1000]
       ·  mov QWORD PTR [rsp+0x8],r14              ·  push rbx
       ·  mov QWORD PTR [rsp+0x10],r15             ·  mov rbx,rsi
       ·  cmp rax,0x20                             ·  mov rsi,rdi
       ·  jae L7                            L1:
L2:                                                ·  mov rdi,r10
       ·  mov rcx,rax                              ·  mov rcx,rbp
       ·  shl rcx,0x5                              ·  lea r9,[rbx+r11*4]
       ·  mov r9d,0x0                              ·  lea r8,[rsi+0x80]
       ·  cmp r9,0x20                       L2:
       ·  jae L6                                0.01  mov rdx,r9
L3:                                             0.01  mov rax,rdi
    0.03  mov r10d,0x0                          0.01  pxor xmm3,xmm3
    0.03  mov r11d,0x0                      L3:
    0.03  mov r13,r9                            0.25  movd xmm4,DWORD PTR [rdx]
    0.03  cmp r10,0x20                          0.25  movdqu xmm1,XMMWORD PTR [rax]
    0.03  jae L5                                0.25  sub rax,0xffffffffffffff80
L4:                                             0.25  add rdx,0x4
    1.00  lea r14,[rcx+r10*1]                   0.25  movdqu xmm0,XMMWORD PTR [rax-0x80]
    1.00  mov r14d,DWORD PTR [rdx+r14*4]        0.25  pshufd xmm2,xmm4,0x0
    1.00  mov r15d,DWORD PTR [r8+r13*4]         0.25  pmuludq xmm1,xmm2
    1.00  add r10,0x1                           0.25  psrlq xmm0,0x20
    1.00  imul r14d,r15d                        0.25  psrlq xmm2,0x20
    1.00  add r11d,r14d                         0.25  pmuludq xmm0,xmm2
    1.00  add r13,0x20                          0.25  pshufd xmm1,xmm1,0x8
    1.00  cmp r10,0x20                          0.25  pshufd xmm0,xmm0,0x8
    1.00  jb L4                                 0.25  punpckldq xmm1,xmm0
L5:                                             0.25  paddd xmm3,xmm1
    0.03  lea r10,[rcx+r9*1]                    0.25  cmp rcx,rax
    0.03  mov DWORD PTR [rdi+r10*4],r11d        0.25  jne L3
    0.03  add r9,0x1                            0.01  movups XMMWORD PTR [rsi],xmm3
    0.03  cmp r9,0x20                           0.01  add rsi,0x10
    0.03  jb L3                                 0.01  add rdi,0x10
L6:                                             0.01  add rcx,0x10
       ·  add rax,0x1                           0.01  cmp rsi,r8
       ·  cmp rax,0x20                          0.01  jne L2
       ·  jb L2                                    ·  add r11,0x20
L7:                                                ·  cmp r11,0x400
       ·  mov r13,QWORD PTR [rsp]                  ·  jne L1
       ·  mov r14,QWORD PTR [rsp+0x8]              ·  pop rbx
       ·  mov r15,QWORD PTR [rsp+0x10]             ·  pop rbp
       ·  mov rax,rdi                              ·  ret
       ·  mov rdx,rsi                                 nop WORD PTR [rax+rax*1+0x0]
       ·  add rsp,0x18
       ·  ret
L8:
       ·  mov eax,0x0
       ·  cmp rcx,0x3ff
       ·  seta al
       ·  mov r10d,0x0
       ·  cmp r9,0x3ff
       ·  seta r10b
       ·  and eax,r10d
       ·  mov r10d,0x0
       ·  cmp rsi,0x3ff
       ·  seta r10b
       ·  and r10d,eax
       ·  mov rax,r10
       ·  ret
L9:
       ·  sub rsp,0x10
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L10
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L14
L10:
       ·  mov r10,rcx
       ·  shl r10,0x2
       ·  cmp r10,0x0
       ·  jne L11
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L14
L11:
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L13
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  ja L12
       ·  mov QWORD PTR [rsp],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,r8
       ·  jmp L14
L12:
          mov eax,0x0
          jmp L18
L13:
          mov eax,0x0
          jmp L18
L14:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L17
       ·  shl r9,0x2
       ·  cmp r9,0x0
       ·  je L17
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,r8
       ·  sub r15,r10
       ·  cmp rsi,r15
       ·  ja L16
       ·  sub r10,r8
       ·  cmp r9,r10
       ·  ja L15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L17
L15:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L18
L16:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L18
L17:
       ·  mov esi,0x1
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov r10,rsi
       ·  mov rsi,rax
       ·  mov rax,r10
L18:
       ·  add rsp,0x10
       ·  ret
a call starts here:
       ·  call L9
       ·  cmp eax,0x0
       ·  jne L19
          ud2
L19:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 9.32 for this machine code.
