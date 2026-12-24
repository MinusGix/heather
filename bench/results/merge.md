# merge: three buffers, and two places that move by turns

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The buffer goes from one loop to the function that copies the rest, and that can't be read. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 3.34 (4.49) | 2.99 (3.05) | 1.95 (2.13) | 2.70 (3.60) |
| 131,072 | 12.03 (15.22) | 10.52 (12.50) | 9.94 (10.92) | 11.70 (13.89) |
| 2,097,152 | 16.76 (18.13) | 11.65 (15.14) | 12.84 (13.47) | 12.87 (15.01) |
| instructions | 20.66 | 12.58 | 11.61 | 13.12 |
| bytes of code | 314 | 193 | 217 | 581 |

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
       ·  sub rsp,0x18                             ·  push r14
       ·  mov rax,0x0                              ·  xor eax,eax
       ·  mov r10,0x0                              ·  mov r14,rcx
L1:                                                ·  push r13
    1.00  mov r11,0x0                              ·  mov r13,rdi
    1.00  cmp rax,rcx                              ·  mov rdi,rsi
    1.00  setb r11b                                ·  push r12
    1.00  mov QWORD PTR [rsp+0x8],rsi              ·  mov r12,rdx
    1.00  mov rsi,0x0                              ·  push rbp
    1.00  cmp r10,r9                               ·  mov rbp,r8
    1.00  setb sil                                 ·  push rbx
    1.00  and r11d,esi                             ·  xor ebx,ebx
    1.00  cmp r11b,0x0                             ·  test rdx,rdx
    1.00  je L4                                    ·  je L4
    0.99  mov esi,DWORD PTR [rdx+rax*4]            ·  test r8,r8
    0.99  mov r11d,DWORD PTR [r8+r10*4]            ·  jne L3
    0.99  cmp esi,r11d                                jmp L4
    0.99  ja L2                                       nop WORD PTR [rax+rax*1+0x0]
    0.49  mov r11,rax                       L1:
    0.49  add r11,r10                           0.49  mov edx,ecx
    0.49  mov DWORD PTR [rdi+r11*4],esi         0.49  add rax,0x1
    0.49  add rax,0x1                           0.49  mov DWORD PTR [rsi],edx
    0.49  mov rsi,QWORD PTR [rsp+0x8]           0.49  cmp rbx,rbp
    0.49  jmp L3                                0.49  jae L4
L2:                                         L2:
    0.50  mov rsi,rax                           0.99  cmp rax,r12
    0.50  add rsi,r10                           0.99  jae L6
    0.50  mov DWORD PTR [rdi+rsi*4],r11d    L3:
    0.50  add r10,0x1                           0.99  mov ecx,DWORD PTR [rdi+rax*4]
    0.50  mov rsi,QWORD PTR [rsp+0x8]           0.99  mov edx,DWORD PTR [r14+rbx*4]
L3:                                             0.99  lea rsi,[rbx+rax*1]
    0.99  jmp L1                                0.99  lea rsi,[r13+rsi*4+0x0]
L4:                                             0.99  cmp edx,ecx
       ·  mov rsi,r10                           0.99  jae L1
       ·  mov r10,QWORD PTR [rsp+0x8]           0.50  add rbx,0x1
       ·  mov r11,rax                           0.50  mov DWORD PTR [rsi],edx
L5:                                             0.50  cmp rbx,rbp
    0.01  mov QWORD PTR [rsp+0x8],r10           0.50  jb L2
    0.01  mov r10,0x0                       L4:
    0.01  cmp rax,rcx                              ·  cmp rax,r12
    0.01  setb r10b                                ·  jae L6
    0.01  mov QWORD PTR [rsp+0x10],r15             ·  mov rdx,r12
    0.01  mov r15,0x0                              ·  lea rsi,[rdi+rax*4]
    0.01  cmp rsi,r9                               ·  sub rdx,rax
    0.01  setbe r15b                               ·  add rax,rbx
    0.01  and r10d,r15d                            ·  shl rdx,0x2
    0.01  cmp r10b,0x0                             ·  lea rdi,[r13+rax*4+0x0]
    0.01  je L6                                    ·  call 401030 <_init+0x30>
    0.01  mov r10d,DWORD PTR [rdx+rax*4]           ·  cmp rbx,rbp
    0.01  mov r15,rax                              ·  jae L7
    0.01  add r15,rsi                       L5:
    0.01  mov DWORD PTR [rdi+r15*4],r10d              sub rbp,rbx
    0.01  add rax,0x1                                 add r12,rbx
    0.01  mov r15,QWORD PTR [rsp+0x10]                lea rsi,[r14+rbx*4]
    0.01  mov r10,QWORD PTR [rsp+0x8]                 pop rbx
    0.01  jmp L5                                      lea rdi,[r13+r12*4+0x0]
L6:                                                   lea rdx,[rbp*4+0x0]
       ·  mov rax,r11                                 pop rbp
       ·  mov rdx,rdi                                 pop r12
       ·  mov r15,QWORD PTR [rsp+0x10]                pop r13
       ·  mov rdi,QWORD PTR [rsp+0x8]                 pop r14
L7:                                                   jmp <_init+0x30>
       ·  mov r10,0x0                                 nop WORD PTR [rax+rax*1+0x0]
       ·  cmp rsi,r9                        L6:
       ·  setb r10b                                   mov r12,rax
       ·  mov r11,0x0                                 cmp rbx,rbp
       ·  cmp rax,rcx                                 jb L5
       ·  setbe r11b                        L7:
       ·  and r10d,r11d                            ·  pop rbx
       ·  cmp r10b,0x0                             ·  pop rbp
       ·  je L8                                    ·  pop r12
          mov r10d,DWORD PTR [r8+rsi*4]            ·  pop r13
          mov r11,rsi                              ·  pop r14
          add r11,rax                              ·  ret
          mov DWORD PTR [rdx+r11*4],r10d              cs nop WORD PTR [rax+rax*1+0x0]
          add rsi,0x1                                 nop DWORD PTR [rax+rax*1+0x0]
          jmp L7                                   ·  in .plt
L8:                                             0.06  in __memcpy_avx512_unaligned_erms
       ·  mov rax,rdx
       ·  mov rdx,rdi
       ·  add rsp,0x18
       ·  ret
          nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `c25812c68228a443` for this machine code.
