# merge: three buffers, and two places that move by turns

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

About as fast as gcc -O2, with nearly the same instructions. How well the processor learns the data decides here, from run to run. Both choose the smaller word with a jump, and add up the place in the result in each round. That is right for this data: [by hand, without the jump](../what-if/steers/merge.s), it takes 10 cycles here, and no less than with it when the words don't fit in the cache. **This was written for older machine code, with 12.91 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.81 (2.34–4.03) | 2.78 (2.19–3.28) | 2.03 (1.89–2.13) | 2.76 (2.72–3.06) |
| 131,072 | 11.05 (10.91–11.10) | 10.47 (10.27–10.65) | 9.76 (9.57–9.92) | 12.06 (11.76–13.28) |
| 2,097,152 | 12.47 (12.09–12.82) | 11.61 (11.55–11.80) | 11.31 (11.03–11.38) | 13.21 (13.06–14.37) |
| instructions | 11.34 | 12.58 | 11.61 | 13.12 |
| bytes of code | 679 | 193 | 217 | 581 |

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
       ·  sub rsp,0x10                             ·  xor eax,eax
       ·  mov eax,0x0                              ·  mov r14,rcx
       ·  mov r10d,0x0                             ·  push r13
       ·  mov QWORD PTR [rsp],r15                  ·  mov r13,rdi
       ·  cmp rax,rcx                              ·  mov rdi,rsi
       ·  jae L5                                   ·  push r12
L2:                                                ·  mov r12,rdx
    1.00  cmp r10,r9                               ·  push rbp
    1.00  jae L4                                   ·  mov rbp,r8
    0.99  mov r11d,DWORD PTR [rdx+rax*4]           ·  push rbx
    0.99  mov r15d,DWORD PTR [r8+r10*4]            ·  xor ebx,ebx
    0.99  cmp r11d,r15d                            ·  test rdx,rdx
    0.99  ja L3                                    ·  je L4
    0.49  lea r15,[rax+r10*1]                      ·  test r8,r8
    0.49  mov DWORD PTR [rdi+r15*4],r11d           ·  jne L3
    0.49  add rax,0x1                                 jmp L4
    0.49  cmp rax,rcx                                 nop WORD PTR [rax+rax*1+0x0]
    0.49  jb L2                             L1:
          jmp L5                                0.49  mov edx,ecx
L3:                                             0.49  add rax,0x1
    0.50  lea r11,[rax+r10*1]                   0.49  mov DWORD PTR [rsi],edx
    0.50  mov DWORD PTR [rdi+r11*4],r15d        0.49  cmp rbx,rbp
    0.50  add r10,0x1                           0.49  jae L4
    0.50  cmp rax,rcx                       L2:
    0.50  jb L2                                 0.99  cmp rax,r12
          jmp L5                                0.99  jae L6
L4:                                         L3:
       ·  mov r15,QWORD PTR [rsp]               0.99  mov ecx,DWORD PTR [rdi+rax*4]
       ·  mov r11,rsi                           0.99  mov edx,DWORD PTR [r14+rbx*4]
       ·  mov rsi,r10                           0.99  lea rsi,[rbx+rax*1]
       ·  mov r10,r11                           0.99  lea rsi,[r13+rsi*4+0x0]
       ·  jmp L6                                0.99  cmp edx,ecx
L5:                                             0.99  jae L1
          mov r15,QWORD PTR [rsp]               0.50  add rbx,0x1
          mov r11,rsi                           0.50  mov DWORD PTR [rsi],edx
          mov rsi,r10                           0.50  cmp rbx,rbp
          mov r10,r11                           0.50  jb L2
L6:                                         L4:
       ·  mov QWORD PTR [rsp],r14                  ·  cmp rax,r12
       ·  mov QWORD PTR [rsp+0x8],r15              ·  jae L6
       ·  mov r11,rax                              ·  mov rdx,r12
       ·  cmp rax,rcx                              ·  lea rsi,[rdi+rax*4]
       ·  jae L9                                   ·  sub rdx,rax
L7:                                                ·  add rax,rbx
    0.01  cmp rsi,r9                               ·  shl rdx,0x2
    0.01  ja L8                                    ·  lea rdi,[r13+rax*4+0x0]
    0.01  mov r14d,DWORD PTR [rdx+rax*4]           ·  call <_init+0x30>
    0.01  lea r15,[rax+rsi*1]                      ·  cmp rbx,rbp
    0.01  mov DWORD PTR [rdi+r15*4],r14d           ·  jae L7
    0.01  add rax,0x1                       L5:
    0.01  cmp rax,rcx                                 sub rbp,rbx
    0.01  jb L7                                       add r12,rbx
       ·  jmp L9                                      lea rsi,[r14+rbx*4]
L8:                                                   pop rbx
          mov rax,r11                                 lea rdi,[r13+r12*4+0x0]
          mov r14,QWORD PTR [rsp]                     lea rdx,[rbp*4+0x0]
          mov r15,QWORD PTR [rsp+0x8]                 pop rbp
          mov rdx,rdi                                 pop r12
          mov rdi,r10                                 pop r13
          jmp L10                                     pop r14
L9:                                                   jmp <_init+0x30>
       ·  mov rax,r11                                 nop WORD PTR [rax+rax*1+0x0]
       ·  mov r14,QWORD PTR [rsp]           L6:
       ·  mov r15,QWORD PTR [rsp+0x8]                 mov r12,rax
       ·  mov rdx,rdi                                 cmp rbx,rbp
       ·  mov rdi,r10                                 jb L5
L10:                                        L7:
       ·  cmp rsi,r9                               ·  pop rbx
       ·  jae L13                                  ·  pop rbp
L11:                                               ·  pop r12
          cmp rax,rcx                              ·  pop r13
          ja L12                                   ·  pop r14
          mov r10d,DWORD PTR [r8+rsi*4]            ·  ret
          lea r11,[rsi+rax*1]                         cs nop WORD PTR [rax+rax*1+0x0]
          mov DWORD PTR [rdx+r11*4],r10d              nop DWORD PTR [rax+rax*1+0x0]
          add rsi,0x1                              ·  in .plt
          cmp rsi,r9                            0.06  in __memcpy_avx512_unaligned_erms
          jb L11
          jmp L13
L12:
          mov rax,rdx
          mov rdx,rdi
          jmp L14
L13:
       ·  mov rax,rdx
       ·  mov rdx,rdi
L14:
       ·  add rsp,0x10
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
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 11.34 for this machine code.
