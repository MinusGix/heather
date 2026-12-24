# merge: three buffers, and two places that move by turns

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2 here, with nearly the same instructions. Both choose the smaller word with a jump, and add up the place in the result in each round. That is right for this data: [by hand, without the jump](../what-if/steers/merge.s), it takes 10 cycles here, and no less than with it when the words don't fit in the cache.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.70 (2.70) | 3.02 (3.03) | 2.09 (2.09) | 2.78 (2.84) |
| 131,072 | 11.16 (11.19) | 10.47 (13.03) | 9.28 (9.76) | 11.69 (11.77) |
| 2,097,152 | 12.27 (12.46) | 11.29 (14.45) | 10.46 (10.53) | 12.72 (12.90) |
| instructions | 12.91 | 12.58 | 11.61 | 13.12 |
| bytes of code | 717 | 193 | 217 | 581 |

## Heather

```heather
// Merge two sorted lists into a third.
import std::word;
import std::data::list::buffer;

// What is left of `xs`, from place `i` on. `j` words of the other list are out already.
fn copy_rest(k: Nat, out: &mut Buffer(u32, k), xs, ys: List<u32>, i, j: u64, room: len(xs) + len(ys) <= k, small: k < pow(2, 64)) → Unit {
    let mut i = i;
    while i.toNat() < len(xs) && j.toNat() <= len(ys) {
        out[i + j] := xs[i];
        i := i + 1;
    }
}

fn merge(to, xs, ys: List<u32>, room: len(xs) + len(ys) <= len(to), small: len(to) < pow(2, 64)) → List<u32> {
    let mut out = Buffer::mk(to, room);
    let mut i: u64 = 0;
    let mut j: u64 = 0;
    while i.toNat() < len(xs) && j.toNat() < len(ys) {
        if xs[i] <= ys[j] {
            out[i + j] := xs[i];
            i := i + 1;
        } else {
            out[i + j] := ys[j];
            j := j + 1;
        }
    }
    copy_rest(len(xs) + len(ys), &mut out, xs, ys, i, j, by omega, by omega);
    copy_rest(len(xs) + len(ys), &mut out, ys, xs, j, i, by omega, by omega);
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void merge(uint32_t *restrict to, const uint32_t *xs, size_t n, const uint32_t *ys, size_t m) {
    size_t i = 0, j = 0;
    while (i < n && j < m) {
        if (xs[i] <= ys[j]) { to[i + j] = xs[i]; i++; }
        else { to[i + j] = ys[j]; j++; }
    }
    while (i < n) { to[i + j] = xs[i]; i++; }
    while (j < m) { to[i + j] = ys[j]; j++; }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                     gcc -O2
L1:                                                ·  push r14
       ·  sub rsp,0x18                             ·  xor eax,eax
       ·  mov eax,0x0                              ·  mov r14,rcx
       ·  mov r10d,0x0                             ·  push r13
       ·  mov QWORD PTR [rsp],r14                  ·  mov r13,rdi
       ·  mov QWORD PTR [rsp+0x8],r15              ·  mov rdi,rsi
       ·  cmp rax,rcx                              ·  push r12
       ·  jae L6                                   ·  mov r12,rdx
L2:                                                ·  push rbp
    1.00  cmp r10,r9                               ·  mov rbp,r8
    1.00  jae L5                                   ·  push rbx
    0.99  mov r11d,DWORD PTR [rdx+rax*4]           ·  xor ebx,ebx
    0.99  mov r14d,DWORD PTR [r8+r10*4]            ·  test rdx,rdx
    0.99  cmp r11d,r14d                            ·  je L4
    0.99  ja L3                                    ·  test r8,r8
    0.49  mov r14,rax                              ·  jne L3
    0.49  add r14,r10                                 jmp L4
    0.49  mov DWORD PTR [rdi+r14*4],r11d              nop WORD PTR [rax+rax*1+0x0]
    0.49  add rax,0x1                       L1:
    0.49  jmp L4                                0.49  mov edx,ecx
L3:                                             0.49  add rax,0x1
    0.50  mov r11,rax                           0.49  mov DWORD PTR [rsi],edx
    0.50  add r11,r10                           0.49  cmp rbx,rbp
    0.50  mov DWORD PTR [rdi+r11*4],r14d        0.49  jae L4
    0.50  add r10,0x1                       L2:
L4:                                             0.99  cmp rax,r12
    0.99  cmp rax,rcx                           0.99  jae L6
    0.99  jb L2                             L3:
          jmp L6                                0.99  mov ecx,DWORD PTR [rdi+rax*4]
L5:                                             0.99  mov edx,DWORD PTR [r14+rbx*4]
       ·  mov r14,QWORD PTR [rsp]               0.99  lea rsi,[rbx+rax*1]
       ·  mov r15,QWORD PTR [rsp+0x8]           0.99  lea rsi,[r13+rsi*4+0x0]
       ·  mov r11,rsi                           0.99  cmp edx,ecx
       ·  mov rsi,r10                           0.99  jae L1
       ·  mov r10,r11                           0.50  add rbx,0x1
       ·  jmp L7                                0.50  mov DWORD PTR [rsi],edx
L6:                                             0.50  cmp rbx,rbp
          mov r14,QWORD PTR [rsp]               0.50  jb L2
          mov r15,QWORD PTR [rsp+0x8]       L4:
          mov r11,rsi                              ·  cmp rax,r12
          mov rsi,r10                              ·  jae L6
          mov r10,r11                              ·  mov rdx,r12
L7:                                                ·  lea rsi,[rdi+rax*4]
       ·  mov QWORD PTR [rsp],r13                  ·  sub rdx,rax
       ·  mov QWORD PTR [rsp+0x8],r14              ·  add rax,rbx
       ·  mov QWORD PTR [rsp+0x10],r15             ·  shl rdx,0x2
       ·  mov r11,rax                              ·  lea rdi,[r13+rax*4+0x0]
       ·  cmp rax,rcx                              ·  call <_init+0x30>
       ·  jae L10                                  ·  cmp rbx,rbp
L8:                                                ·  jae L7
    0.01  cmp rsi,r9                        L5:
    0.01  ja L9                                       sub rbp,rbx
    0.01  mov r13d,DWORD PTR [rdx+rax*4]              add r12,rbx
    0.01  mov r14,rax                                 lea rsi,[r14+rbx*4]
    0.01  add r14,rsi                                 pop rbx
    0.01  mov DWORD PTR [rdi+r14*4],r13d              lea rdi,[r13+r12*4+0x0]
    0.01  add rax,0x1                                 lea rdx,[rbp*4+0x0]
    0.01  cmp rax,rcx                                 pop rbp
    0.01  jb L8                                       pop r12
       ·  jmp L10                                     pop r13
L9:                                                   pop r14
          mov rax,r11                                 jmp <_init+0x30>
          mov r13,QWORD PTR [rsp]                     nop WORD PTR [rax+rax*1+0x0]
          mov r14,QWORD PTR [rsp+0x8]       L6:
          mov r15,QWORD PTR [rsp+0x10]                mov r12,rax
          mov rdx,rdi                                 cmp rbx,rbp
          mov rdi,r10                                 jb L5
          jmp L11                           L7:
L10:                                               ·  pop rbx
       ·  mov rax,r11                              ·  pop rbp
       ·  mov r13,QWORD PTR [rsp]                  ·  pop r12
       ·  mov r14,QWORD PTR [rsp+0x8]              ·  pop r13
       ·  mov r15,QWORD PTR [rsp+0x10]             ·  pop r14
       ·  mov rdx,rdi                              ·  ret
       ·  mov rdi,r10                                 cs nop WORD PTR [rax+rax*1+0x0]
L11:                                                  nop DWORD PTR [rax+rax*1+0x0]
       ·  mov QWORD PTR [rsp],r15                  ·  in .plt
       ·  cmp rsi,r9                            0.06  in __memcpy_avx512_unaligned_erms
       ·  jae L14
L12:
          cmp rax,rcx
          ja L13
          mov r10d,DWORD PTR [r8+rsi*4]
          mov r11,rsi
          add r11,rax
          mov DWORD PTR [rdx+r11*4],r10d
          add rsi,0x1
          cmp rsi,r9
          jb L12
          jmp L14
L13:
          mov r15,QWORD PTR [rsp]
          mov rax,rdx
          mov rdx,rdi
          jmp L15
L14:
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rdx
       ·  mov rdx,rdi
L15:
       ·  add rsp,0x18
       ·  ret
L16:
       ·  mov rax,rsi
       ·  sub rax,rcx
       ·  mov r10d,0x0
       ·  cmp rcx,rsi
       ·  setbe r10b
       ·  mov r11d,0x0
       ·  cmp r9,rax
       ·  setbe r11b
       ·  and r10d,r11d
       ·  mov rax,r10
       ·  ret
L17:
       ·  sub rsp,0x20
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  mov r10,rcx
       ·  shl r10,0x2
       ·  mov r11d,0x0
       ·  cmp rax,0x0
       ·  sete r11b
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15d,0x0
       ·  cmp r10,0x0
       ·  sete r15b
       ·  or r11d,r15d
       ·  mov r15,rdx
       ·  sub r15,rdi
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,rdi
       ·  sub r14,rdx
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov r13d,0x0
       ·  cmp rax,r15
       ·  setbe r13b
       ·  mov r15d,0x0
       ·  cmp r10,r14
       ·  setbe r15b
       ·  and r13d,r15d
       ·  or r11d,r13d
       ·  cmp r11b,0x0
       ·  je L19
       ·  mov r10,r9
       ·  shl r10,0x2
       ·  mov r11d,0x0
       ·  cmp rax,0x0
       ·  sete r11b
       ·  mov r13d,0x0
       ·  cmp r10,0x0
       ·  sete r13b
       ·  or r11d,r13d
       ·  mov r13,r8
       ·  sub r13,rdi
       ·  mov r14,rdi
       ·  sub r14,r8
       ·  mov r15d,0x0
       ·  cmp rax,r13
       ·  setbe r15b
       ·  mov eax,0x0
       ·  cmp r10,r14
       ·  setbe al
       ·  and r15d,eax
       ·  or r11d,r15d
       ·  cmp r11b,0x0
       ·  je L18
       ·  mov eax,0x1
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L20
L18:
          mov eax,0x0
          cmp r10,0x0
          sete al
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L20
L19:
          mov eax,0x0
          cmp r10,0x0
          sete al
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
L20:
       ·  add rsp,0x20
       ·  ret
a call starts here:
       ·  call L17
       ·  cmp eax,0x0
       ·  jne L21
          ud2
L21:
       ·  call L16
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 12.91 for this machine code.
