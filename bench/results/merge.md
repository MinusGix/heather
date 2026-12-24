# merge: three buffers, and two places that move by turns

2026-12-24 07:06 UTC, commit 74d79f5b5 with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2 here, with nearly the same instructions. Both choose the smaller word with a jump, and add up the place in the result in each round.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.71 (2.82) | 2.90 (3.02) | 2.08 (2.13) | 2.70 (2.70) |
| 131,072 | 10.88 (14.23) | 10.49 (12.26) | 9.28 (10.70) | 11.87 (11.91) |
| 2,097,152 | 11.89 (14.87) | 11.53 (14.66) | 10.86 (12.58) | 13.04 (13.10) |
| instructions | 13.41 | 12.58 | 11.61 | 13.12 |
| bytes of code | 719 | 193 | 217 | 581 |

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
       ·  mov rax,0x0                              ·  mov r14,rcx
       ·  mov r10,0x0                              ·  push r13
       ·  mov QWORD PTR [rsp],r14                  ·  mov r13,rdi
       ·  mov QWORD PTR [rsp+0x8],r15              ·  mov rdi,rsi
L2:                                                ·  push r12
    1.00  cmp rax,rcx                              ·  mov r12,rdx
    1.00  jae L5                                   ·  push rbp
    1.00  cmp r10,r9                               ·  mov rbp,r8
    1.00  jae L4                                   ·  push rbx
    0.99  mov r11d,DWORD PTR [rdx+rax*4]           ·  xor ebx,ebx
    0.99  mov r14d,DWORD PTR [r8+r10*4]            ·  test rdx,rdx
    0.99  cmp r11d,r14d                            ·  je L4
    0.99  ja L3                                    ·  test r8,r8
    0.49  mov r14,rax                              ·  jne L3
    0.49  add r14,r10                                 jmp L4
    0.49  mov DWORD PTR [rdi+r14*4],r11d              nop WORD PTR [rax+rax*1+0x0]
    0.49  add rax,0x1                       L1:
    0.49  jmp L2                                0.49  mov edx,ecx
L3:                                             0.49  add rax,0x1
    0.50  mov r11,rax                           0.49  mov DWORD PTR [rsi],edx
    0.50  add r11,r10                           0.49  cmp rbx,rbp
    0.50  mov DWORD PTR [rdi+r11*4],r14d        0.49  jae L4
    0.50  add r10,0x1                       L2:
    0.50  jmp L2                                0.99  cmp rax,r12
L4:                                             0.99  jae L6
       ·  mov r14,QWORD PTR [rsp]           L3:
       ·  mov r15,QWORD PTR [rsp+0x8]           0.99  mov ecx,DWORD PTR [rdi+rax*4]
       ·  mov r11,rsi                           0.99  mov edx,DWORD PTR [r14+rbx*4]
       ·  mov rsi,r10                           0.99  lea rsi,[rbx+rax*1]
       ·  mov r10,r11                           0.99  lea rsi,[r13+rsi*4+0x0]
       ·  jmp L6                                0.99  cmp edx,ecx
L5:                                             0.99  jae L1
          mov r14,QWORD PTR [rsp]               0.50  add rbx,0x1
          mov r15,QWORD PTR [rsp+0x8]           0.50  mov DWORD PTR [rsi],edx
          mov r11,rsi                           0.50  cmp rbx,rbp
          mov rsi,r10                           0.50  jb L2
          mov r10,r11                       L4:
L6:                                                ·  cmp rax,r12
       ·  mov QWORD PTR [rsp],r13                  ·  jae L6
       ·  mov QWORD PTR [rsp+0x8],r14              ·  mov rdx,r12
       ·  mov QWORD PTR [rsp+0x10],r15             ·  lea rsi,[rdi+rax*4]
       ·  mov r11,rax                              ·  sub rdx,rax
L7:                                                ·  add rax,rbx
    0.01  cmp rax,rcx                              ·  shl rdx,0x2
    0.01  jae L9                                   ·  lea rdi,[r13+rax*4+0x0]
    0.01  cmp rsi,r9                               ·  call <_init+0x30>
    0.01  ja L8                                    ·  cmp rbx,rbp
    0.01  mov r13d,DWORD PTR [rdx+rax*4]           ·  jae L7
    0.01  mov r14,rax                       L5:
    0.01  add r14,rsi                                 sub rbp,rbx
    0.01  mov DWORD PTR [rdi+r14*4],r13d              add r12,rbx
    0.01  add rax,0x1                                 lea rsi,[r14+rbx*4]
    0.01  jmp L7                                      pop rbx
L8:                                                   lea rdi,[r13+r12*4+0x0]
          mov rax,r11                                 lea rdx,[rbp*4+0x0]
          mov r13,QWORD PTR [rsp]                     pop rbp
          mov r14,QWORD PTR [rsp+0x8]                 pop r12
          mov r15,QWORD PTR [rsp+0x10]                pop r13
          mov rdx,rdi                                 pop r14
          mov rdi,r10                                 jmp <_init+0x30>
          jmp L10                                     nop WORD PTR [rax+rax*1+0x0]
L9:                                         L6:
       ·  mov rax,r11                                 mov r12,rax
       ·  mov r13,QWORD PTR [rsp]                     cmp rbx,rbp
       ·  mov r14,QWORD PTR [rsp+0x8]                 jb L5
       ·  mov r15,QWORD PTR [rsp+0x10]      L7:
       ·  mov rdx,rdi                              ·  pop rbx
       ·  mov rdi,r10                              ·  pop rbp
L10:                                               ·  pop r12
       ·  mov QWORD PTR [rsp],r15                  ·  pop r13
L11:                                               ·  pop r14
       ·  cmp rsi,r9                               ·  ret
       ·  jae L13                                     cs nop WORD PTR [rax+rax*1+0x0]
          cmp rax,rcx                                 nop DWORD PTR [rax+rax*1+0x0]
          ja L12                                   ·  in .plt
          mov r10d,DWORD PTR [r8+rsi*4]         0.06  in __memcpy_avx512_unaligned_erms
          mov r11,rsi
          add r11,rax
          mov DWORD PTR [rdx+r11*4],r10d
          add rsi,0x1
          jmp L11
L12:
          mov r15,QWORD PTR [rsp]
          mov rax,rdx
          mov rdx,rdi
          jmp L14
L13:
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rdx
       ·  mov rdx,rdi
L14:
       ·  add rsp,0x18
       ·  ret
L15:
       ·  mov rax,rsi
       ·  sub rax,rcx
       ·  mov r10,0x0
       ·  cmp rcx,rsi
       ·  setbe r10b
       ·  mov r11,0x0
       ·  cmp r9,rax
       ·  setbe r11b
       ·  and r10d,r11d
       ·  mov rax,r10
       ·  ret
L16:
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
       ·  je L18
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
       ·  je L17
       ·  mov rax,0x1
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L19
L17:
          mov r10,0x0
          cmp rax,0x0
          sete r10b
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          mov rax,r10
          jmp L19
L18:
          mov r10,0x0
          cmp rax,0x0
          sete r10b
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          mov rax,r10
L19:
       ·  add rsp,0x20
       ·  ret
a call starts here:
       ·  call L16
       ·  cmp eax,0x0
       ·  jne L20
          ud2
L20:
       ·  call L15
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop
```

`code` in bench/programs.toml is `01f1b01dd03db762` for this machine code.
