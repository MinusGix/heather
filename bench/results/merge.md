# merge: three buffers, and two places that move by turns

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test is made with 0s and 1s, and a register goes to the stack and back in each round. That costs little next to the jump that nobody can predict: which of the two words is smaller.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 3.73 (3.73) | 3.01 (3.02) | 2.01 (2.12) | 2.69 (3.30) |
| 131,072 | 12.02 (13.29) | 10.43 (12.97) | 9.28 (10.98) | 12.14 (13.25) |
| 2,097,152 | 13.17 (16.63) | 11.54 (14.75) | 10.78 (11.50) | 13.04 (15.68) |
| instructions | 21.04 | 12.58 | 11.61 | 13.12 |
| bytes of code | 785 | 193 | 217 | 581 |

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
Heather                                      gcc -O2
L1:                                                 ·  push r14
       ·  sub rsp,0x18                              ·  xor eax,eax
       ·  mov rax,0x0                               ·  mov r14,rcx
       ·  mov r10,0x0                               ·  push r13
L2:                                                 ·  mov r13,rdi
    1.00  mov r11,0x0                               ·  mov rdi,rsi
    1.00  cmp rax,rcx                               ·  push r12
    1.00  setb r11b                                 ·  mov r12,rdx
    1.00  mov QWORD PTR [rsp+0x8],rsi               ·  push rbp
    1.00  mov rsi,0x0                               ·  mov rbp,r8
    1.00  cmp r10,r9                                ·  push rbx
    1.00  setb sil                                  ·  xor ebx,ebx
    1.00  and r11d,esi                              ·  test rdx,rdx
    1.00  cmp r11b,0x0                              ·  je L4
    1.00  je L5                                     ·  test r8,r8
    0.99  mov esi,DWORD PTR [rdx+rax*4]             ·  jne L3
    0.99  mov r11d,DWORD PTR [r8+r10*4]                jmp L4
    0.99  cmp esi,r11d                                 nop WORD PTR [rax+rax*1+0x0]
    0.99  ja L3                              L1:
    0.49  mov r11,rax                            0.49  mov edx,ecx
    0.49  add r11,r10                            0.49  add rax,0x1
    0.49  mov DWORD PTR [rdi+r11*4],esi          0.49  mov DWORD PTR [rsi],edx
    0.49  add rax,0x1                            0.49  cmp rbx,rbp
    0.49  mov rsi,QWORD PTR [rsp+0x8]            0.49  jae L4
    0.49  jmp L4                             L2:
L3:                                              0.99  cmp rax,r12
    0.50  mov rsi,rax                            0.99  jae L6
    0.50  add rsi,r10                        L3:
    0.50  mov DWORD PTR [rdi+rsi*4],r11d         0.99  mov ecx,DWORD PTR [rdi+rax*4]
    0.50  add r10,0x1                            0.99  mov edx,DWORD PTR [r14+rbx*4]
    0.50  mov rsi,QWORD PTR [rsp+0x8]            0.99  lea rsi,[rbx+rax*1]
L4:                                              0.99  lea rsi,[r13+rsi*4+0x0]
    0.99  jmp L2                                 0.99  cmp edx,ecx
L5:                                              0.99  jae L1
       ·  mov rsi,r10                            0.50  add rbx,0x1
       ·  mov r10,QWORD PTR [rsp+0x8]            0.50  mov DWORD PTR [rsi],edx
       ·  mov r11,rax                            0.50  cmp rbx,rbp
L6:                                              0.50  jb L2
    0.01  mov QWORD PTR [rsp+0x8],r10        L4:
    0.01  mov r10,0x0                               ·  cmp rax,r12
    0.01  cmp rax,rcx                               ·  jae L6
    0.01  setb r10b                                 ·  mov rdx,r12
    0.01  mov QWORD PTR [rsp+0x10],r15              ·  lea rsi,[rdi+rax*4]
    0.01  mov r15,0x0                               ·  sub rdx,rax
    0.01  cmp rsi,r9                                ·  add rax,rbx
    0.01  setbe r15b                                ·  shl rdx,0x2
    0.01  and r10d,r15d                             ·  lea rdi,[r13+rax*4+0x0]
    0.01  cmp r10b,0x0                              ·  call <_init+0x30>
    0.01  je L7                                     ·  cmp rbx,rbp
    0.01  mov r10d,DWORD PTR [rdx+rax*4]            ·  jae L7
    0.01  mov r15,rax                        L5:
    0.01  add r15,rsi                                  sub rbp,rbx
    0.01  mov DWORD PTR [rdi+r15*4],r10d               add r12,rbx
    0.01  add rax,0x1                                  lea rsi,[r14+rbx*4]
    0.01  mov r15,QWORD PTR [rsp+0x10]                 pop rbx
    0.01  mov r10,QWORD PTR [rsp+0x8]                  lea rdi,[r13+r12*4+0x0]
    0.01  jmp L6                                       lea rdx,[rbp*4+0x0]
L7:                                                    pop rbp
       ·  mov rax,r11                                  pop r12
       ·  mov rdx,rdi                                  pop r13
       ·  mov r15,QWORD PTR [rsp+0x10]                 pop r14
       ·  mov rdi,QWORD PTR [rsp+0x8]                  jmp <_init+0x30>
L8:                                                    nop WORD PTR [rax+rax*1+0x0]
       ·  mov r10,0x0                        L6:
       ·  cmp rsi,r9                                   mov r12,rax
       ·  setb r10b                                    cmp rbx,rbp
       ·  mov r11,0x0                                  jb L5
       ·  cmp rax,rcx                        L7:
       ·  setbe r11b                                ·  pop rbx
       ·  and r10d,r11d                             ·  pop rbp
       ·  cmp r10b,0x0                              ·  pop r12
       ·  je L9                                     ·  pop r13
          mov r10d,DWORD PTR [r8+rsi*4]             ·  pop r14
          mov r11,rsi                               ·  ret
          add r11,rax                                  cs nop WORD PTR [rax+rax*1+0x0]
          mov DWORD PTR [rdx+r11*4],r10d               nop DWORD PTR [rax+rax*1+0x0]
          add rsi,0x1                               ·  in .plt
          jmp L8                                 0.06  in __memcpy_avx512_unaligned_erms
L9:
       ·  mov rax,rdx
       ·  mov rdx,rdi
       ·  add rsp,0x18
       ·  ret
L10:
       ·  cmp rcx,rsi
       ·  ja L11
       ·  mov rax,rsi
       ·  sub rax,rcx
       ·  mov r10,0x0
       ·  cmp r9,rax
       ·  setbe r10b
       ·  mov rax,r10
       ·  jmp L12
L11:
          mov rax,0x0
L12:
       ·  ret
L13:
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
       ·  je L14
       ·  mov rax,rdi
       ·  mov rdi,r11
       ·  mov r11,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp],r15
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  jmp L15
L14:
          mov rsi,r10
          mov r8,QWORD PTR [rsp]
          mov r9,QWORD PTR [rsp+0x8]
          jmp L17
L15:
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
       ·  jne L16
          mov rdi,rax
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov rax,rsi
          mov rsi,r10
          jmp L17
L16:
       ·  mov rsi,0x1
       ·  mov rdi,rax
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov rax,rsi
       ·  mov rsi,r10
L17:
       ·  add rsp,0x20
       ·  ret
a call starts here:
       ·  call L13
       ·  cmp eax,0x0
       ·  jne L18
          ud2
L18:
       ·  call L10
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `41b246015da1c266` for this machine code.
