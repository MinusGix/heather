# merge: three buffers, and two places that move by turns

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

About as fast as gcc -O2, with nearly the same instructions. How well the processor learns the data decides here, from run to run. Both choose the smaller word with a jump, and add up the place in the result in each round. That is right for this data: [by hand, without the jump](../what-if/steers/merge.s), it takes 10 cycles here, and no less than with it when the words don't fit in the cache. **This was written for older machine code, with 12.91 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.53 (2.20–2.76) | 2.80 (2.08–3.22) | 2.01 (1.85–2.10) | 2.75 (2.66–3.06) |
| 131,072 | 10.85 (10.66–11.18) | 10.47 (9.89–10.66) | 9.76 (9.55–9.88) | 11.92 (11.53–13.28) |
| 2,097,152 | 11.95 (11.64–12.71) | 11.45 (11.33–11.59) | 11.03 (10.84–11.35) | 13.14 (12.28–14.20) |
| instructions | 11.35 | 12.58 | 11.61 | 13.12 |
| bytes of code | 699 | 193 | 217 | 581 |

## Heather

```heather
// Merge two sorted lists into a third.
import std::word;
import std::data::list::buffer;

// What is left of `xs`, from place `i` on. `j` words of the other list are out already.
fn copy_rest(
    k: ℕ,
    out: &mut Buffer(u32, k),
    xs, ys: List<u32>,
    i, j: u64,
    room: xs.len() + ys.len() <= k,
    small: Fits<u64>(k),
) → Unit {
    let mut i := i;
    while i.toNat() < xs.len() && j.toNat() <= ys.len() {
        out[i + j] := xs[i];
        i := i + 1;
    }
}

fn merge(to, xs, ys: List<u32>, room: xs.len() + ys.len() <= to.len(), small: Fits<u64>(to.len())) → List<u32> {
    let mut out := Buffer::mk(to, room);
    let mut i: u64 := 0;
    let mut j: u64 := 0;
    while i.toNat() < xs.len() && j.toNat() < ys.len() {
        if xs[i] <= ys[j] {
            out[i + j] := xs[i];
            i := i + 1;
        } else {
            out[i + j] := ys[j];
            j := j + 1;
        }
    }
    copy_rest(xs.len() + ys.len(), &mut out, xs, ys, i, j, by omega, by omega);
    copy_rest(xs.len() + ys.len(), &mut out, ys, xs, j, i, by omega, by omega);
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
          int3                                     ·  push r14
          int3                                     ·  xor eax,eax
          int3                                     ·  mov r14,rcx
          int3                                     ·  push r13
          int3                                     ·  mov r13,rdi
          int3                                     ·  mov rdi,rsi
          int3                                     ·  push r12
          int3                                     ·  mov r12,rdx
          int3                                     ·  push rbp
          int3                                     ·  mov rbp,r8
          int3                                     ·  push rbx
          int3                                     ·  xor ebx,ebx
          int3                                     ·  test rdx,rdx
          int3                                     ·  je L4
          int3                                     ·  test r8,r8
          int3                                     ·  jne L3
          int3                                        jmp L4
          int3                                        nop WORD PTR [rax+rax*1+0x0]
          int3                              L1:
          int3                                  0.49  mov edx,ecx
          int3                                  0.49  add rax,0x1
          int3                                  0.49  mov DWORD PTR [rsi],edx
          int3                                  0.49  cmp rbx,rbp
          int3                                  0.49  jae L4
          int3                              L2:
          int3                                  0.99  cmp rax,r12
          int3                                  0.99  jae L6
          int3                              L3:
          int3                                  0.99  mov ecx,DWORD PTR [rdi+rax*4]
          int3                                  0.99  mov edx,DWORD PTR [r14+rbx*4]
          int3                                  0.99  lea rsi,[rbx+rax*1]
          int3                                  0.99  lea rsi,[r13+rsi*4+0x0]
          int3                                  0.99  cmp edx,ecx
          int3                                  0.99  jae L1
          int3                                  0.50  add rbx,0x1
          int3                                  0.50  mov DWORD PTR [rsi],edx
L1:                                             0.50  cmp rbx,rbp
       ·  sub rsp,0x10                          0.50  jb L2
       ·  mov eax,0x0                       L4:
       ·  mov r10d,0x0                             ·  cmp rax,r12
       ·  mov QWORD PTR [rsp],r15                  ·  jae L6
       ·  cmp rax,rcx                              ·  mov rdx,r12
       ·  jae L5                                   ·  lea rsi,[rdi+rax*4]
L2:                                                ·  sub rdx,rax
    1.00  cmp r10,r9                               ·  add rax,rbx
    1.00  jae L4                                   ·  shl rdx,0x2
    0.99  mov r11d,DWORD PTR [rdx+rax*4]           ·  lea rdi,[r13+rax*4+0x0]
    0.99  mov r15d,DWORD PTR [r8+r10*4]            ·  call <_init+0x30>
    0.99  cmp r11d,r15d                            ·  cmp rbx,rbp
    0.99  ja L3                                    ·  jae L7
    0.49  lea r15,[rax+r10*1]               L5:
    0.49  mov DWORD PTR [rdi+r15*4],r11d              sub rbp,rbx
    0.49  add rax,0x1                                 add r12,rbx
    0.49  cmp rax,rcx                                 lea rsi,[r14+rbx*4]
    0.49  jb L2                                       pop rbx
          jmp L5                                      lea rdi,[r13+r12*4+0x0]
L3:                                                   lea rdx,[rbp*4+0x0]
    0.50  lea r11,[rax+r10*1]                         pop rbp
    0.50  mov DWORD PTR [rdi+r11*4],r15d              pop r12
    0.50  add r10,0x1                                 pop r13
    0.50  cmp rax,rcx                                 pop r14
    0.50  jb L2                                       jmp <_init+0x30>
          jmp L5                                      nop WORD PTR [rax+rax*1+0x0]
L4:                                         L6:
       ·  mov r15,QWORD PTR [rsp]                     mov r12,rax
       ·  mov r11,rax                                 cmp rbx,rbp
       ·  mov rax,r10                                 jb L5
       ·  mov r10,rsi                       L7:
       ·  mov rsi,r11                              ·  pop rbx
       ·  jmp L6                                   ·  pop rbp
L5:                                                ·  pop r12
          mov r15,QWORD PTR [rsp]                  ·  pop r13
          mov r11,rax                              ·  pop r14
          mov rax,r10                              ·  ret
          mov r10,rsi                                 cs nop WORD PTR [rax+rax*1+0x0]
          mov rsi,r11                                 nop DWORD PTR [rax+rax*1+0x0]
L6:                                                ·  in .plt
       ·  cmp rax,r9                            0.06  in __memcpy_avx512_unaligned_erms
       ·  ja L9
       ·  mov QWORD PTR [rsp],r14
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r11,rsi
       ·  cmp rsi,rcx
       ·  jae L8
L7:
    0.01  mov r14d,DWORD PTR [rdx+rsi*4]
    0.01  lea r15,[rsi+rax*1]
    0.01  mov DWORD PTR [rdi+r15*4],r14d
    0.01  add rsi,0x1
    0.01  cmp rsi,rcx
    0.01  jb L7
L8:
       ·  mov rsi,r11
       ·  mov r14,QWORD PTR [rsp]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov rdx,rdi
       ·  mov rdi,r10
       ·  jmp L10
L9:
          mov rdx,rdi
          mov rdi,r10
L10:
       ·  cmp rsi,rcx
       ·  ja L13
       ·  cmp rax,r9
       ·  jae L12
L11:
          mov ecx,DWORD PTR [r8+rax*4]
          lea r10,[rax+rsi*1]
          mov DWORD PTR [rdx+r10*4],ecx
          add rax,0x1
          cmp rax,r9
          jb L11
L12:
       ·  mov rax,rdx
       ·  mov rdx,rdi
       ·  jmp L14
L13:
          mov rax,rdx
          mov rdx,rdi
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
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 11.35 for this machine code.
