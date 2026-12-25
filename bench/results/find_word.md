# find_word: a search for a word, with vector registers and a comparison where they say yes

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The first place of a word in a text, with a theorem that it is the first one. At 64 places in a round the first and the last letter are compared, and all letters only where both are right. C has `memmem` of its library here, which is made for this and takes about twice as long. Rust compares at each place, as `windows` and `position` say. **This was written for older machine code, with 2.21 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.16 (0.15–0.16) | 0.43 (0.40–0.44) | 0.44 (0.43–0.45) | 5.49 (5.48–5.49) |
| 524,288 | 0.15 (0.14–0.15) | 0.45 (0.45–0.46) | 0.45 (0.45–0.46) | 5.03 (4.80–5.29) |
| 16,777,216 | 0.23 (0.23–0.24) | 0.57 (0.57–0.61) | 0.61 (0.56–0.63) | 5.26 (5.21–5.91) |
| instructions | 2.32 | 2.06 | 2.06 | 25.87 |
| bytes of code | 1269 | 52 | 52 | 122 |

## Heather

```heather
// The first place of a word in a text, or `n`. The library's search looks at 64 places in a round.
import std::text::find_word;

fn find_word(
    word, xs: List<u8>,
    m, n: u64,
    some: 0 < m.toNat(),
    all: m.toNat() <= word.len(),
    fits: n.toNat() <= xs.len(),
) → u64 {
    std::text::find_word::find_word(word, xs, m, n, 0, some, all, fits)
}

theorem finds(
    word, xs: List<u8>, m, n: u64, some: 0 < m.toNat(), all: m.toNat() <= word.len(), fits: n.toNat() <= xs.len(),
): FirstPlace(word, xs, m.toNat(), n.toNat(), 0, find_word(word, xs, m, n, some, all, fits).toNat()) {
    find_word_finds(word, xs, m, n, 0, some, all, fits)
}
```

## C

```c
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <string.h>

size_t find_word(const uint8_t *word, const uint8_t *xs, size_t m, size_t n) {
    const uint8_t *found = memmem(xs, n, word, m);
    return found ? (size_t)(found - xs) : n;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
L1:                                                          ·  push rbp
       ·  sub rsp,0x10                                       ·  mov rbp,rsi
       ·  movzx eax,BYTE PTR [rdi]                           ·  push rbx
       ·  lea rcx,[r8-0x1]                                   ·  mov rbx,rcx
       ·  movzx esi,BYTE PTR [rdi+rcx*1]                     ·  mov rcx,rdx
       ·  lea r10,[r9-0x40]                                  ·  mov rdx,rdi
       ·  movq xmm0,rax                                      ·  mov rsi,rbx
       ·  punpcklbw xmm0,xmm0                                ·  mov rdi,rbp
       ·  punpcklwd xmm0,xmm0                                ·  sub rsp,0x8
       ·  pshufd xmm0,xmm0,0x0                               ·  call <__memmem>
       ·  movq xmm1,rsi                                      ·  mov rdx,rax
       ·  punpcklbw xmm1,xmm1                                ·  sub rdx,rbp
       ·  punpcklwd xmm1,xmm1                                ·  test rax,rax
       ·  pshufd xmm1,xmm1,0x0                               ·  mov rax,rbx
       ·  mov r11d,0x0                                       ·  cmovne rax,rdx
       ·  mov QWORD PTR [rsp],r14                            ·  add rsp,0x8
       ·  mov QWORD PTR [rsp+0x8],r15                        ·  pop rbx
       ·  cmp r9,0x40                                        ·  pop rbp
       ·  jb L6                                              ·  ret
L2:                                                             cs nop WORD PTR [rax+rax*1+0x0]
    0.02  cmp r11,r10                                           xchg ax,ax
    0.02  ja L5                                              ·  in .plt
    0.02  mov r14,r10                                     2.03  in __memmem
    0.02  sub r14,r11                                     0.01  in __memcmp_evex_movbe
    0.02  cmp rcx,r14
    0.02  ja L4
    0.01  movdqu xmm2,XMMWORD PTR [rdx+r11*1]
    0.01  movdqu xmm3,XMMWORD PTR [rdx+r11*1+0x10]
    0.01  movdqu xmm4,XMMWORD PTR [rdx+r11*1+0x20]
    0.01  movdqu xmm5,XMMWORD PTR [rdx+r11*1+0x30]
    0.01  lea r14,[r11+rcx*1]
    0.01  movdqu xmm6,XMMWORD PTR [rdx+r14*1]
    0.01  movdqu xmm7,XMMWORD PTR [rdx+r14*1+0x10]
    0.01  movdqu xmm8,XMMWORD PTR [rdx+r14*1+0x20]
    0.01  movdqu xmm9,XMMWORD PTR [rdx+r14*1+0x30]
    0.01  pcmpeqb xmm2,xmm0
    0.01  pcmpeqb xmm3,xmm0
    0.01  pcmpeqb xmm4,xmm0
    0.01  pcmpeqb xmm5,xmm0
    0.01  pcmpeqb xmm6,xmm1
    0.01  pcmpeqb xmm7,xmm1
    0.01  pcmpeqb xmm8,xmm1
    0.01  pcmpeqb xmm9,xmm1
    0.01  pand xmm2,xmm6
    0.01  pand xmm3,xmm7
    0.01  pand xmm4,xmm8
    0.01  pand xmm5,xmm9
    0.01  por xmm2,xmm3
    0.01  por xmm2,xmm4
    0.01  por xmm2,xmm5
    0.01  pmovmskb r14d,xmm2
    0.01  cmp r14d,0x0
    0.01  jne L3
    0.01  add r11,0x40
    0.01  cmp r9,0x40
    0.01  jae L2
          jmp L6
L3:
          mov r10,r11
          mov r14,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L7
L4:
       ·  mov r10,r11
       ·  mov r14,QWORD PTR [rsp]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L7
L5:
          mov r10,r11
          mov r14,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L7
L6:
          mov r10,r11
          mov r14,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
L7:
       ·  cmp r9,0x40
       ·  jb L8
       ·  lea r11,[r9-0x40]
       ·  cmp r10,r11
       ·  ja L8
       ·  sub r11,r10
       ·  cmp rcx,r11
       ·  ja L8
          movdqu xmm0,XMMWORD PTR [rdx+r10*1]
          movdqu xmm1,XMMWORD PTR [rdx+r10*1+0x10]
          movdqu xmm2,XMMWORD PTR [rdx+r10*1+0x20]
          movdqu xmm3,XMMWORD PTR [rdx+r10*1+0x30]
          lea r11,[r10+rcx*1]
          movdqu xmm4,XMMWORD PTR [rdx+r11*1]
          movdqu xmm5,XMMWORD PTR [rdx+r11*1+0x10]
          movdqu xmm6,XMMWORD PTR [rdx+r11*1+0x20]
          movdqu xmm7,XMMWORD PTR [rdx+r11*1+0x30]
          movq xmm8,rax
          punpcklbw xmm8,xmm8
          punpcklwd xmm8,xmm8
          pshufd xmm8,xmm8,0x0
          pcmpeqb xmm0,xmm8
          pcmpeqb xmm1,xmm8
          pcmpeqb xmm2,xmm8
          pcmpeqb xmm3,xmm8
          movq xmm8,rsi
          punpcklbw xmm8,xmm8
          punpcklwd xmm8,xmm8
          pshufd xmm8,xmm8,0x0
          pcmpeqb xmm4,xmm8
          pcmpeqb xmm5,xmm8
          pcmpeqb xmm6,xmm8
          pcmpeqb xmm7,xmm8
          pand xmm0,xmm4
          pand xmm1,xmm5
          pand xmm2,xmm6
          pand xmm3,xmm7
          pmovmskb r11d,xmm0
          mov QWORD PTR [rsp],r15
          pmovmskb r15d,xmm1
          shl r15,0x10
          or r11,r15
          pmovmskb r15d,xmm2
          shl r15,0x20
          or r11,r15
          pmovmskb r15d,xmm3
          shl r15,0x30
          or r11,r15
          mov r15d,0x40
          bsf r15,r11
          add r10,r15
          mov r15,QWORD PTR [rsp]
L8:
       ·  lea r11,[r9-0x40]
       ·  movq xmm0,rax
       ·  punpcklbw xmm0,xmm0
       ·  punpcklwd xmm0,xmm0
       ·  pshufd xmm0,xmm0,0x0
       ·  movq xmm1,rsi
       ·  punpcklbw xmm1,xmm1
       ·  punpcklwd xmm1,xmm1
       ·  pshufd xmm1,xmm1,0x0
       ·  mov QWORD PTR [rsp],r15
       ·  cmp r10,r9
       ·  ja L18
L9:
    0.06  mov rax,r9
    0.06  sub rax,r10
    0.06  cmp r8,rax
    0.06  ja L17
    0.06  mov eax,0x0
    0.06  cmp rax,r8
    0.06  jae L12
L10:
    0.07  lea rsi,[r10+rax*1]
    0.07  movzx esi,BYTE PTR [rdx+rsi*1]
    0.07  movzx r15d,BYTE PTR [rdi+rax*1]
    0.07  cmp sil,r15b
    0.07  jne L11
    0.01  add rax,0x1
    0.01  cmp rax,r8
    0.01  jb L10
       ·  jmp L12
L11:
    0.06  mov eax,0x0
    0.06  cmp r8,0x0
    0.06  seta al
    0.06  jmp L13
L12:
       ·  mov esi,0x0
       ·  cmp rax,r8
       ·  setne sil
       ·  mov rax,rsi
L13:
    0.06  cmp al,0x0
    0.06  je L19
    0.06  add r10,0x1
    0.06  cmp r9,0x40
    0.06  jb L15
L14:
    0.06  cmp r10,r11
    0.06  ja L15
          mov rax,r11
          sub rax,r10
          cmp rcx,rax
          ja L15
          movdqu xmm2,XMMWORD PTR [rdx+r10*1]
          movdqu xmm3,XMMWORD PTR [rdx+r10*1+0x10]
          movdqu xmm4,XMMWORD PTR [rdx+r10*1+0x20]
          movdqu xmm5,XMMWORD PTR [rdx+r10*1+0x30]
          lea rax,[r10+rcx*1]
          movdqu xmm6,XMMWORD PTR [rdx+rax*1]
          movdqu xmm7,XMMWORD PTR [rdx+rax*1+0x10]
          movdqu xmm8,XMMWORD PTR [rdx+rax*1+0x20]
          movdqu xmm9,XMMWORD PTR [rdx+rax*1+0x30]
          pcmpeqb xmm2,xmm0
          pcmpeqb xmm3,xmm0
          pcmpeqb xmm4,xmm0
          pcmpeqb xmm5,xmm0
          pcmpeqb xmm6,xmm1
          pcmpeqb xmm7,xmm1
          pcmpeqb xmm8,xmm1
          pcmpeqb xmm9,xmm1
          pand xmm2,xmm6
          pand xmm3,xmm7
          pand xmm4,xmm8
          pand xmm5,xmm9
          por xmm2,xmm3
          por xmm2,xmm4
          por xmm2,xmm5
          pmovmskb eax,xmm2
          cmp eax,0x0
          jne L15
          add r10,0x40
          cmp r9,0x40
          jae L14
L15:
    0.06  cmp r9,0x40
    0.06  jb L16
    0.06  cmp r10,r11
    0.06  ja L16
          mov rax,r11
          sub rax,r10
          cmp rcx,rax
          ja L16
          movdqu xmm2,XMMWORD PTR [rdx+r10*1]
          movdqu xmm3,XMMWORD PTR [rdx+r10*1+0x10]
          movdqu xmm4,XMMWORD PTR [rdx+r10*1+0x20]
          movdqu xmm5,XMMWORD PTR [rdx+r10*1+0x30]
          lea rax,[r10+rcx*1]
          movdqu xmm6,XMMWORD PTR [rdx+rax*1]
          movdqu xmm7,XMMWORD PTR [rdx+rax*1+0x10]
          movdqu xmm8,XMMWORD PTR [rdx+rax*1+0x20]
          movdqu xmm9,XMMWORD PTR [rdx+rax*1+0x30]
          pcmpeqb xmm2,xmm0
          pcmpeqb xmm3,xmm0
          pcmpeqb xmm4,xmm0
          pcmpeqb xmm5,xmm0
          pcmpeqb xmm6,xmm1
          pcmpeqb xmm7,xmm1
          pcmpeqb xmm8,xmm1
          pcmpeqb xmm9,xmm1
          pand xmm2,xmm6
          pand xmm3,xmm7
          pand xmm4,xmm8
          pand xmm5,xmm9
          pmovmskb eax,xmm2
          pmovmskb esi,xmm3
          shl rsi,0x10
          or rax,rsi
          pmovmskb esi,xmm4
          shl rsi,0x20
          or rax,rsi
          pmovmskb esi,xmm5
          shl rsi,0x30
          or rax,rsi
          mov esi,0x40
          bsf rsi,rax
          add r10,rsi
L16:
    0.06  cmp r10,r9
    0.06  jbe L9
          jmp L18
L17:
          mov rax,r10
          mov r15,QWORD PTR [rsp]
          jmp L20
L18:
          mov rax,r10
          mov r15,QWORD PTR [rsp]
          jmp L20
L19:
       ·  mov rax,r10
       ·  mov r15,QWORD PTR [rsp]
L20:
       ·  mov rcx,r9
       ·  sub rcx,rax
       ·  mov edx,0x0
       ·  cmp rax,r9
       ·  setbe dl
       ·  mov esi,0x0
       ·  cmp r8,rcx
       ·  setbe sil
       ·  and edx,esi
       ·  cmp dl,0x0
       ·  cmovne r9,rax
       ·  mov rax,r9
       ·  add rsp,0x10
       ·  ret
L21:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp r9,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  mov r10d,0x0
       ·  cmp r8,0x0
       ·  seta r10b
       ·  and r10d,eax
       ·  mov rax,r10
       ·  ret
a call starts here:
       ·  call L21
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`instructions` in bench/programs.toml is 2.32 for this machine code.
