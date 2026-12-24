# utf8_valid: many tests in a row

2026-12-24 05:18 UTC, commit d72afa70e with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself. gcc asks that first, and needs 7 instructions for a byte where we need 150. **This was written for older machine code.**

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 8.82 (8.93) | 1.33 (1.33) | 1.34 (1.38) | 1.29 (1.29) |
| 524,288 | 9.65 (9.78) | 4.88 (5.01) | 5.18 (5.19) | 4.97 (5.05) |
| 16,777,216 | 9.83 (9.99) | 5.30 (5.34) | 5.52 (5.53) | 5.32 (5.32) |
| instructions | 38.25 | 6.74 | 6.74 | 7.25 |
| bytes of code | 796 | 303 | 303 | 244 |

## Heather

```heather
// Whether bytes are valid UTF-8 (the table in section 3.9 of the Unicode standard).
import std::word;

fn follows(b: u8) → Bool { b & 0xc0 == 0x80 }

// The byte at a place, or 0, which follows no other byte.
fn byte_at(xs: List<u8>, n, i: u64, fits: n.toNat() <= len(xs)) → u8 { if i < n { xs[i] } else { 0 } }

// How long the character is that starts with `b`, or 0 if there is none.
fn width(b, c, d, e: u8) → u64 {
    if b < 0x80 { 1 } else if b < 0xc2 { 0 } else if b < 0xe0 { if follows(c) { 2 } else { 0 } } else if b < 0xf0 { if follows(c) && follows(d) && (b != 0xe0 || 0xa0 <= c) && (b != 0xed || c < 0xa0) { 3 } else { 0 } } else if b < 0xf5 { if follows(c) && follows(d) && follows(e) && (b != 0xf0 || 0x90 <= c) && (b != 0xf4 || c < 0x90) { 4 } else { 0 } } else { 0 }
}

fn utf8_valid(xs: List<u8>, n: u64, fits: n.toNat() <= len(xs)) → Bool {
    let mut i = 0;
    let mut good = true;
    while i < n {
        let w = width(xs[i], byte_at(xs, n, i + 1, fits), byte_at(xs, n, i + 2, fits), byte_at(xs, n, i + 3, fits));
        if 0 < w && w <= n - i {
            i := i + w;
        } else {
            good := false;
            i := n;
        }
    }
    good
}
```

## C

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static bool follows(uint8_t b) { return (b & 0xc0) == 0x80; }

bool utf8_valid(const uint8_t *xs, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t b = xs[i];
        size_t left = n - i;
        if (b < 0x80) {
            i += 1;
        } else if (b < 0xc2) {
            return false;
        } else if (b < 0xe0) {
            if (left < 2 || !follows(xs[i + 1])) return false;
            i += 2;
        } else if (b < 0xf0) {
            if (left < 3 || !follows(xs[i + 1]) || !follows(xs[i + 2])) return false;
            if ((b == 0xe0 && xs[i + 1] < 0xa0) || (b == 0xed && xs[i + 1] >= 0xa0)) return false;
            i += 3;
        } else if (b < 0xf5) {
            if (left < 4 || !follows(xs[i + 1]) || !follows(xs[i + 2]) || !follows(xs[i + 3])) return false;
            if ((b == 0xf0 && xs[i + 1] < 0x90) || (b == 0xf4 && xs[i + 1] >= 0x90)) return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  test rsi,rsi
       ·  mov rax,0x0                               ·  je L4
       ·  mov rcx,0x1                               ·  xor edx,edx
L2:                                                 ·  jmp L3
    0.88  cmp rax,rdx                                  nop DWORD PTR [rax+0x0]
    0.88  jae L30                            L1:
    0.88  movzx esi,BYTE PTR [rdi+rax*1]         0.78  add rdx,0x1
    0.88  mov r8,rax                         L2:
    0.88  add r8,0x1                             0.81  cmp rdx,rsi
    0.88  cmp r8,rdx                             0.81  jae L4
    0.88  jae L3                             L3:
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]          0.88  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.88  jmp L4                                 0.88  test cl,cl
L3:                                              0.88  jns L1
       ·  mov r8,0x0                             0.09  cmp cl,0xc1
L4:                                              0.09  jbe L10
    0.88  mov r9,rax                             0.09  mov rax,rsi
    0.88  add r9,0x2                             0.09  sub rax,rdx
    0.88  cmp r9,rdx                             0.09  cmp cl,0xdf
    0.88  jae L5                                 0.09  ja L5
    0.88  movzx r9d,BYTE PTR [rdi+r9*1]          0.06  cmp rax,0x1
    0.88  jmp L6                                 0.06  je L10
L5:                                              0.06  movzx eax,BYTE PTR [rdi+rdx*1+0x1]
       ·  mov r9,0x0                             0.06  and eax,0xffffffc0
L6:                                              0.06  cmp al,0x80
    0.88  mov r10,rax                            0.06  jne L10
    0.88  add r10,0x3                            0.06  add rdx,0x2
    0.88  cmp r10,rdx                            0.06  cmp rdx,rsi
    0.88  jae L7                                 0.06  jb L3
    0.87  movzx r10d,BYTE PTR [rdi+r10*1]    L4:
    0.87  jmp L8                                    ·  mov eax,0x1
L7:                                                 ·  ret
       ·  mov r10,0x0                                  xchg ax,ax
L8:                                          L5:
    0.88  cmp sil,0x80                           0.03  cmp cl,0xef
    0.88  jae L9                                 0.03  ja L7
    0.78  mov rsi,0x1                            0.03  cmp rax,0x2
    0.78  jmp L24                                0.03  jbe L10
L9:                                              0.03  movzx r8d,BYTE PTR [rdi+rdx*1+0x1]
    0.09  cmp sil,0xc2                           0.03  mov eax,r8d
    0.09  jae L10                                0.03  and eax,0xffffffc0
          mov rsi,0x0                            0.03  cmp al,0x80
          jmp L24                                0.03  jne L10
L10:                                             0.03  movzx eax,BYTE PTR [rdi+rdx*1+0x2]
    0.09  cmp sil,0xe0                           0.03  and eax,0xffffffc0
    0.09  jae L12                                0.03  cmp al,0x80
    0.06  and r8d,0xc0                           0.03  jne L10
    0.06  cmp r8b,0x80                           0.03  cmp cl,0xe0
    0.06  jne L11                                0.03  je L9
    0.06  mov rsi,0x2                            0.03  cmp cl,0xed
    0.06  jmp L24                                0.03  jne L6
L11:                                                   cmp r8b,0x9f
          mov rsi,0x0                                  ja L10
          jmp L24                            L6:
L12:                                             0.03  add rdx,0x3
    0.03  cmp sil,0xf0                           0.03  jmp L2
    0.03  jae L17                                      nop DWORD PTR [rax+0x0]
    0.03  mov r10,r8                         L7:
    0.03  and r10d,0xc0                                cmp rax,0x3
    0.03  cmp r10b,0x80                                setbe al
    0.03  jne L16                                      cmp cl,0xf4
    0.03  and r9d,0xc0                                 seta r8b
    0.03  cmp r9b,r10b                                 or al,r8b
    0.03  jne L15                                      jne L10
    0.03  mov r9,0x0                                   movzx r9d,BYTE PTR [rdi+rdx*1+0x1]
    0.03  cmp sil,0xe0                                 mov r8d,r9d
    0.03  setne r9b                                    and r8d,0xffffffc0
    0.03  mov r10,0x9f                                 cmp r8b,0x80
    0.03  mov r11,0x0                                  jne L11
    0.03  cmp r10b,r8b                                 movzx r8d,BYTE PTR [rdi+rdx*1+0x2]
    0.03  setb r11b                                    and r8d,0xffffffc0
    0.03  or r9d,r11d                                  cmp r8b,0x80
    0.03  cmp r9b,0x0                                  jne L11
    0.03  je L14                                       movzx r8d,BYTE PTR [rdi+rdx*1+0x3]
    0.03  mov r9,0x0                                   and r8d,0xffffffc0
    0.03  cmp sil,0xed                                 cmp r8b,0x80
    0.03  setne r9b                                    jne L11
    0.03  mov rsi,0x0                                  cmp cl,0xf0
    0.03  cmp r8b,0xa0                                 je L12
    0.03  setb sil                                     cmp r9b,0x8f
    0.03  or r9d,esi                                   jbe L8
    0.03  cmp r9b,0x0                                  cmp cl,0xf4
    0.03  je L13                                       je L11
    0.03  mov rsi,0x3                        L8:
    0.03  jmp L24                                      add rdx,0x4
L13:                                                   jmp L2
          mov rsi,0x0                                  nop
          jmp L24                            L9:
L14:                                                   cmp r8b,0x9f
          mov rsi,0x0                                  ja L6
          jmp L24                                      cs nop WORD PTR [rax+rax*1+0x0]
L15:                                         L10:
          mov rsi,0x0                                  xor eax,eax
          jmp L24                            L11:
L16:                                                   ret
          mov rsi,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
          jmp L24                            L12:
L17:                                                   cmp r9b,0x8f
          cmp sil,0xf5                                 ja L8
          jae L23                                      ret
          mov r11,r8                                   nop
          and r11d,0xc0
          cmp r11b,0x80
          jne L22
          and r9d,0xc0
          cmp r9b,r11b
          jne L21
          and r10d,0xc0
          cmp r10b,r11b
          jne L20
          mov r9,0x0
          cmp sil,0xf0
          setne r9b
          mov r10,0x8f
          mov r11,0x0
          cmp r10b,r8b
          setb r11b
          or r9d,r11d
          cmp r9b,0x0
          je L19
          mov r9,0x0
          cmp sil,0xf4
          setne r9b
          mov rsi,0x0
          cmp r8b,0x90
          setb sil
          or r9d,esi
          cmp r9b,0x0
          je L18
          mov rsi,0x4
          jmp L24
L18:
          mov rsi,0x0
          jmp L24
L19:
          mov rsi,0x0
          jmp L24
L20:
          mov rsi,0x0
          jmp L24
L21:
          mov rsi,0x0
          jmp L24
L22:
          mov rsi,0x0
          jmp L24
L23:
          mov rsi,0x0
L24:
    0.88  cmp rsi,0x0
    0.88  jne L25
          mov r8,rdx
          jmp L27
L25:
    0.88  mov r8,rdx
    0.88  sub r8,rax
    0.88  cmp rsi,r8
    0.88  ja L26
    0.88  mov r8,rax
    0.88  add r8,rsi
    0.88  jmp L27
L26:
          mov r8,rdx
L27:
    0.88  cmp rsi,0x0
    0.88  jne L28
          mov rcx,0x0
          mov rax,r8
          jmp L2
L28:
    0.88  mov r9,rdx
    0.88  sub r9,rax
    0.88  cmp rsi,r9
    0.88  ja L29
    0.88  mov rax,r8
    0.88  jmp L2
L29:
          mov rcx,0x0
          mov rax,r8
          jmp L2
L30:
       ·  mov rax,rcx
       ·  ret
L31:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L31
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `ff889799d46cb535` for this machine code.
