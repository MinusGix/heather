# merge: three buffers, and two places that move by turns

2026-12-24 17:22 UTC, commit 0028481ef with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Faster than gcc -O2 here, with nearly the same instructions. Both choose the smaller word with a jump, and add up the place in the result in each round. That is right for this data: [by hand, without the jump](../what-if/steers/merge.s), it takes 10 cycles here, and no less than with it when the words don't fit in the cache. **This was written for older machine code, with 12.91 instructions.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.74 (2.76) | 2.19 (2.20) | 1.93 (1.93) | 2.96 (3.04) |
| 131,072 | 11.21 (11.66) | 10.26 (10.41) | 9.69 (10.46) | 13.26 (13.29) |
| 2,097,152 | 12.34 (13.38) | 11.60 (12.23) | 11.62 (11.76) | 14.26 (14.50) |
| instructions | 11.36 | 12.58 | 11.61 | 13.12 |
| bytes of code | 721 | 193 | 217 | 581 |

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
       ·  mov eax,0x0                               ·  mov r14,rcx
       ·  mov r10d,0x0                              ·  push r13
       ·  mov QWORD PTR [rsp],r14                   ·  mov r13,rdi
       ·  mov QWORD PTR [rsp+0x8],r15               ·  mov rdi,rsi
       ·  cmp rax,rcx                               ·  push r12
       ·  jae L5                                    ·  mov r12,rdx
L2:                                                 ·  push rbp
    1.00  cmp r10,r9                                ·  mov rbp,r8
    1.00  jae L4                                    ·  push rbx
    0.99  mov r11d,DWORD PTR [rdx+rax*4]            ·  xor ebx,ebx
    0.99  mov r14d,DWORD PTR [r8+r10*4]             ·  test rdx,rdx
    0.99  cmp r11d,r14d                             ·  je L4
    0.99  ja L3                                     ·  test r8,r8
    0.49  lea r14,[rax+r10*1]                       ·  jne L3
    0.49  mov DWORD PTR [rdi+r14*4],r11d               jmp L4
    0.49  add rax,0x1                                  nop WORD PTR [rax+rax*1+0x0]
    0.49  cmp rax,rcx                        L1:
    0.49  jb L2                                  0.49  mov edx,ecx
          jmp L5                                 0.49  add rax,0x1
L3:                                              0.49  mov DWORD PTR [rsi],edx
    0.50  lea r11,[rax+r10*1]                    0.49  cmp rbx,rbp
    0.50  mov DWORD PTR [rdi+r11*4],r14d         0.49  jae L4
    0.50  add r10,0x1                        L2:
    0.50  cmp rax,rcx                            0.99  cmp rax,r12
    0.50  jb L2                                  0.99  jae L6
          jmp L5                             L3:
L4:                                              0.99  mov ecx,DWORD PTR [rdi+rax*4]
       ·  mov r14,QWORD PTR [rsp]                0.99  mov edx,DWORD PTR [r14+rbx*4]
       ·  mov r15,QWORD PTR [rsp+0x8]            0.99  lea rsi,[rbx+rax*1]
       ·  mov r11,rsi                            0.99  lea rsi,[r13+rsi*4+0x0]
       ·  mov rsi,r10                            0.99  cmp edx,ecx
       ·  mov r10,r11                            0.99  jae L1
       ·  jmp L6                                 0.50  add rbx,0x1
L5:                                              0.50  mov DWORD PTR [rsi],edx
          mov r14,QWORD PTR [rsp]                0.50  cmp rbx,rbp
          mov r15,QWORD PTR [rsp+0x8]            0.50  jb L2
          mov r11,rsi                        L4:
          mov rsi,r10                               ·  cmp rax,r12
          mov r10,r11                               ·  jae L6
L6:                                                 ·  mov rdx,r12
       ·  mov QWORD PTR [rsp],r13                   ·  lea rsi,[rdi+rax*4]
       ·  mov QWORD PTR [rsp+0x8],r14               ·  sub rdx,rax
       ·  mov QWORD PTR [rsp+0x10],r15              ·  add rax,rbx
       ·  mov r11,rax                               ·  shl rdx,0x2
       ·  cmp rax,rcx                               ·  lea rdi,[r13+rax*4+0x0]
       ·  jae L9                                    ·  call <_init+0x30>
L7:                                                 ·  cmp rbx,rbp
    0.01  cmp rsi,r9                                ·  jae L7
    0.01  ja L8                              L5:
    0.01  mov r13d,DWORD PTR [rdx+rax*4]               sub rbp,rbx
    0.01  lea r14,[rax+rsi*1]                          add r12,rbx
    0.01  mov DWORD PTR [rdi+r14*4],r13d               lea rsi,[r14+rbx*4]
    0.01  add rax,0x1                                  pop rbx
    0.01  cmp rax,rcx                                  lea rdi,[r13+r12*4+0x0]
    0.01  jb L7                                        lea rdx,[rbp*4+0x0]
       ·  jmp L9                                       pop rbp
L8:                                                    pop r12
          mov rax,r11                                  pop r13
          mov r13,QWORD PTR [rsp]                      pop r14
          mov r14,QWORD PTR [rsp+0x8]                  jmp <_init+0x30>
          mov r15,QWORD PTR [rsp+0x10]                 nop WORD PTR [rax+rax*1+0x0]
          mov rdx,rdi                        L6:
          mov rdi,r10                                  mov r12,rax
          jmp L10                                      cmp rbx,rbp
L9:                                                    jb L5
       ·  mov rax,r11                        L7:
       ·  mov r13,QWORD PTR [rsp]                   ·  pop rbx
       ·  mov r14,QWORD PTR [rsp+0x8]               ·  pop rbp
       ·  mov r15,QWORD PTR [rsp+0x10]              ·  pop r12
       ·  mov rdx,rdi                               ·  pop r13
       ·  mov rdi,r10                               ·  pop r14
L10:                                                ·  ret
       ·  mov QWORD PTR [rsp],r15                      cs nop WORD PTR [rax+rax*1+0x0]
       ·  cmp rsi,r9                                   nop DWORD PTR [rax+rax*1+0x0]
       ·  jae L13                                   ·  in .plt
L11:                                             0.06  in __memcpy_avx512_unaligned_erms
          cmp rax,rcx
          ja L12
          mov r10d,DWORD PTR [r8+rsi*4]
          lea r11,[rsi+rax*1]
          mov DWORD PTR [rdx+r11*4],r10d
          add rsi,0x1
          cmp rsi,r9
          jb L11
          jmp L13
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
       ·  mov r10d,0x0
       ·  cmp rcx,rsi
       ·  setbe r10b
       ·  mov r11d,0x0
       ·  cmp r9,rax
       ·  setbe r11b
       ·  and r10d,r11d
       ·  mov rax,r10
       ·  ret
L16:
       ·  sub rsp,0x10
       ·  mov rax,rsi
       ·  shl rax,0x2
       ·  cmp rax,0x0
       ·  jne L17
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L21
L17:
       ·  mov r10,rcx
       ·  shl r10,0x2
       ·  cmp r10,0x0
       ·  jne L18
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L21
L18:
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L20
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  ja L19
       ·  mov QWORD PTR [rsp],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,r8
       ·  jmp L21
L19:
          mov eax,0x0
          jmp L25
L20:
          mov eax,0x0
          jmp L25
L21:
       ·  shl rsi,0x2
       ·  cmp rsi,0x0
       ·  je L24
       ·  shl r9,0x2
       ·  cmp r9,0x0
       ·  je L24
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,r8
       ·  sub r15,r10
       ·  cmp rsi,r15
       ·  ja L23
       ·  sub r10,r8
       ·  cmp r9,r10
       ·  ja L22
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L24
L22:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L25
L23:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L25
L24:
       ·  mov esi,0x1
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov r10,rsi
       ·  mov rsi,rax
       ·  mov rax,r10
L25:
       ·  add rsp,0x10
       ·  ret
a call starts here:
       ·  call L16
       ·  cmp eax,0x0
       ·  jne L26
          ud2
L26:
       ·  call L15
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 11.36 for this machine code.
