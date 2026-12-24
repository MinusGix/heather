# merge: three buffers, and two places that move by turns

2026-12-24 04:34 UTC, commit 6d037cb67  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The test is made with 0s and 1s, and a register goes to the stack and back in each round. That costs little next to the jump that nobody can predict: which of the two words is smaller.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 3.45 (4.30) | 2.84 (3.07) | 2.06 (2.09) | 2.59 (2.70) |
| 131,072 | 11.72 (14.61) | 10.02 (12.39) | 9.32 (10.11) | 11.87 (12.65) |
| 2,097,152 | 13.34 (17.39) | 11.62 (14.20) | 10.67 (12.29) | 13.03 (14.75) |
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
       ·  call 402347 <merge+0x187>                 ·  push r14
       ·  cmp eax,0x0                               ·  xor eax,eax
       ·  jne L1                                    ·  mov r14,rcx
          ud2                                       ·  push r13
L1:                                                 ·  mov r13,rdi
       ·  call 40231a <merge+0x15a>                 ·  mov rdi,rsi
       ·  cmp eax,0x0                               ·  push r12
       ·  jne L2                                    ·  mov r12,rdx
          ud2                                       ·  push rbp
L2:                                                 ·  mov rbp,r8
       ·  sub rsp,0x18                              ·  push rbx
       ·  mov rax,0x0                               ·  xor ebx,ebx
       ·  mov r10,0x0                               ·  test rdx,rdx
L3:                                                 ·  je L4
    1.00  mov r11,0x0                               ·  test r8,r8
    1.00  cmp rax,rcx                               ·  jne L3
    1.00  setb r11b                                    jmp L4
    1.00  mov QWORD PTR [rsp+0x8],rsi                  nop WORD PTR [rax+rax*1+0x0]
    1.00  mov rsi,0x0                        L1:
    1.00  cmp r10,r9                             0.49  mov edx,ecx
    1.00  setb sil                               0.49  add rax,0x1
    1.00  and r11d,esi                           0.49  mov DWORD PTR [rsi],edx
    1.00  cmp r11b,0x0                           0.49  cmp rbx,rbp
    1.00  je L6                                  0.49  jae L4
    0.99  mov esi,DWORD PTR [rdx+rax*4]      L2:
    0.99  mov r11d,DWORD PTR [r8+r10*4]          0.99  cmp rax,r12
    0.99  cmp esi,r11d                           0.99  jae L6
    0.99  ja L4                              L3:
    0.49  mov r11,rax                            0.99  mov ecx,DWORD PTR [rdi+rax*4]
    0.49  add r11,r10                            0.99  mov edx,DWORD PTR [r14+rbx*4]
    0.49  mov DWORD PTR [rdi+r11*4],esi          0.99  lea rsi,[rbx+rax*1]
    0.49  add rax,0x1                            0.99  lea rsi,[r13+rsi*4+0x0]
    0.49  mov rsi,QWORD PTR [rsp+0x8]            0.99  cmp edx,ecx
    0.49  jmp L5                                 0.99  jae L1
L4:                                              0.50  add rbx,0x1
    0.50  mov rsi,rax                            0.50  mov DWORD PTR [rsi],edx
    0.50  add rsi,r10                            0.50  cmp rbx,rbp
    0.50  mov DWORD PTR [rdi+rsi*4],r11d         0.50  jb L2
    0.50  add r10,0x1                        L4:
    0.50  mov rsi,QWORD PTR [rsp+0x8]               ·  cmp rax,r12
L5:                                                 ·  jae L6
    0.99  jmp L3                                    ·  mov rdx,r12
L6:                                                 ·  lea rsi,[rdi+rax*4]
       ·  mov rsi,r10                               ·  sub rdx,rax
       ·  mov r10,QWORD PTR [rsp+0x8]               ·  add rax,rbx
       ·  mov r11,rax                               ·  shl rdx,0x2
L7:                                                 ·  lea rdi,[r13+rax*4+0x0]
    0.01  mov QWORD PTR [rsp+0x8],r10               ·  call 401030 <_init+0x30>
    0.01  mov r10,0x0                               ·  cmp rbx,rbp
    0.01  cmp rax,rcx                               ·  jae L7
    0.01  setb r10b                          L5:
    0.01  mov QWORD PTR [rsp+0x10],r15                 sub rbp,rbx
    0.01  mov r15,0x0                                  add r12,rbx
    0.01  cmp rsi,r9                                   lea rsi,[r14+rbx*4]
    0.01  setbe r15b                                   pop rbx
    0.01  and r10d,r15d                                lea rdi,[r13+r12*4+0x0]
    0.01  cmp r10b,0x0                                 lea rdx,[rbp*4+0x0]
    0.01  je L8                                        pop rbp
    0.01  mov r10d,DWORD PTR [rdx+rax*4]               pop r12
    0.01  mov r15,rax                                  pop r13
    0.01  add r15,rsi                                  pop r14
    0.01  mov DWORD PTR [rdi+r15*4],r10d               jmp <_init+0x30>
    0.01  add rax,0x1                                  nop WORD PTR [rax+rax*1+0x0]
    0.01  mov r15,QWORD PTR [rsp+0x10]       L6:
    0.01  mov r10,QWORD PTR [rsp+0x8]                  mov r12,rax
    0.01  jmp L7                                       cmp rbx,rbp
L8:                                                    jb L5
       ·  mov rax,r11                        L7:
       ·  mov rdx,rdi                               ·  pop rbx
       ·  mov r15,QWORD PTR [rsp+0x10]              ·  pop rbp
       ·  mov rdi,QWORD PTR [rsp+0x8]               ·  pop r12
L9:                                                 ·  pop r13
       ·  mov r10,0x0                               ·  pop r14
       ·  cmp rsi,r9                                ·  ret
       ·  setb r10b                                    cs nop WORD PTR [rax+rax*1+0x0]
       ·  mov r11,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
       ·  cmp rax,rcx                               ·  in .plt
       ·  setbe r11b                             0.06  in __memcpy_avx512_unaligned_erms
       ·  and r10d,r11d
       ·  cmp r10b,0x0
       ·  je L10
          mov r10d,DWORD PTR [r8+rsi*4]
          mov r11,rsi
          add r11,rax
          mov DWORD PTR [rdx+r11*4],r10d
          add rsi,0x1
          jmp L9
L10:
       ·  mov rax,rdx
       ·  mov rdx,rdi
       ·  add rsp,0x18
       ·  ret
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
       ·  je L13
       ·  mov rax,rdi
       ·  mov rdi,r11
       ·  mov r11,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp],r15
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  jmp L14
L13:
          mov rsi,r10
          mov r8,QWORD PTR [rsp]
          mov r9,QWORD PTR [rsp+0x8]
          jmp L16
L14:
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
       ·  jne L15
          mov rdi,rax
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov rax,rsi
          mov rsi,r10
          jmp L16
L15:
       ·  mov rsi,0x1
       ·  mov rdi,rax
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov rax,rsi
       ·  mov rsi,r10
L16:
       ·  add rsp,0x20
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `1b679ed2e5fadb9f` for this machine code.
