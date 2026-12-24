# utf8_valid: many tests in a row

2026-12-24 07:54 UTC, commit 84e85d848  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop, but each round loads four bytes, with a test for each, before it asks whether the first is a letter by itself. gcc asks that first, and needs 7 instructions for a byte where we need 38. **This was written for older machine code.**

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 8.60 (8.70) | 1.33 (1.34) | 1.33 (1.36) | 1.29 (1.29) |
| 524,288 | 9.38 (9.43) | 5.01 (5.05) | 5.23 (5.25) | 5.01 (5.05) |
| 16,777,216 | 9.59 (9.72) | 5.32 (5.40) | 5.57 (5.58) | 5.35 (5.37) |
| instructions | 35.62 | 6.74 | 6.74 | 7.25 |
| bytes of code | 791 | 303 | 303 | 244 |

## Heather

```heather
// Whether bytes are valid UTF-8 (the table in section 3.9 of the Unicode standard).
import std::word;
import std::text::utf8_check;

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

// It is the library's `Utf8::valid`, which says yes for every text and for nothing else.
theorem utf8_valid_iff(xs: List<u8>, n: u64, fits: n.toNat() <= len(xs)): utf8_valid(xs, n, fits) = true ↔ Utf8::IsText(take(xs, n.toNat())) { Utf8::valid_iff(xs, n, fits) }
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
       ·  sub rsp,0x8                               ·  je L4
       ·  mov eax,0x0                               ·  xor edx,edx
       ·  mov ecx,0x1                               ·  jmp L3
       ·  mov QWORD PTR [rsp],r15                      nop DWORD PTR [rax+0x0]
       ·  cmp rax,rdx                        L1:
       ·  jae L31                                0.78  add rdx,0x1
L2:                                          L2:
    0.88  movzx esi,BYTE PTR [rdi+rax*1]         0.81  cmp rdx,rsi
    0.88  lea r8,[rax+0x1]                       0.81  jae L4
    0.88  cmp r8,rdx                         L3:
    0.88  jae L3                                 0.88  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]          0.88  test cl,cl
    0.88  jmp L4                                 0.88  jns L1
L3:                                              0.09  cmp cl,0xc1
       ·  mov r8d,0x0                            0.09  jbe L10
L4:                                              0.09  mov rax,rsi
    0.88  lea r9,[rax+0x2]                       0.09  sub rax,rdx
    0.88  cmp r9,rdx                             0.09  cmp cl,0xdf
    0.88  jae L5                                 0.09  ja L5
    0.88  movzx r9d,BYTE PTR [rdi+r9*1]          0.06  cmp rax,0x1
    0.88  jmp L6                                 0.06  je L10
L5:                                              0.06  movzx eax,BYTE PTR [rdi+rdx*1+0x1]
       ·  mov r9d,0x0                            0.06  and eax,0xffffffc0
L6:                                              0.06  cmp al,0x80
    0.88  lea r10,[rax+0x3]                      0.06  jne L10
    0.88  cmp r10,rdx                            0.06  add rdx,0x2
    0.88  jae L7                                 0.06  cmp rdx,rsi
    0.87  movzx r10d,BYTE PTR [rdi+r10*1]        0.06  jb L3
    0.87  jmp L8                             L4:
L7:                                                 ·  mov eax,0x1
       ·  mov r10d,0x0                              ·  ret
L8:                                                    xchg ax,ax
    0.88  cmp sil,0x80                       L5:
    0.88  jae L9                                 0.03  cmp cl,0xef
    0.78  mov esi,0x1                            0.03  ja L7
    0.78  jmp L24                                0.03  cmp rax,0x2
L9:                                              0.03  jbe L10
    0.09  cmp sil,0xc2                           0.03  movzx r8d,BYTE PTR [rdi+rdx*1+0x1]
    0.09  jae L10                                0.03  mov eax,r8d
          mov ecx,0x0                            0.03  and eax,0xffffffc0
          mov rax,rdx                            0.03  cmp al,0x80
          jmp L30                                0.03  jne L10
L10:                                             0.03  movzx eax,BYTE PTR [rdi+rdx*1+0x2]
    0.09  cmp sil,0xe0                           0.03  and eax,0xffffffc0
    0.09  jae L12                                0.03  cmp al,0x80
    0.06  and r8d,0xc0                           0.03  jne L10
    0.06  cmp r8b,0x80                           0.03  cmp cl,0xe0
    0.06  jne L11                                0.03  je L9
    0.06  mov esi,0x2                            0.03  cmp cl,0xed
    0.06  jmp L24                                0.03  jne L6
L11:                                                   cmp r8b,0x9f
          mov ecx,0x0                                  ja L10
          mov rax,rdx                        L6:
          jmp L30                                0.03  add rdx,0x3
L12:                                             0.03  jmp L2
    0.03  cmp sil,0xf0                                 nop DWORD PTR [rax+0x0]
    0.03  jae L17                            L7:
    0.03  mov r10,r8                                   cmp rax,0x3
    0.03  and r10d,0xc0                                setbe al
    0.03  cmp r10b,0x80                                cmp cl,0xf4
    0.03  jne L16                                      seta r8b
    0.03  and r9d,0xc0                                 or al,r8b
    0.03  cmp r9b,r10b                                 jne L10
    0.03  jne L15                                      movzx r9d,BYTE PTR [rdi+rdx*1+0x1]
    0.03  mov r9d,0x0                                  mov r8d,r9d
    0.03  cmp sil,0xe0                                 and r8d,0xffffffc0
    0.03  setne r9b                                    cmp r8b,0x80
    0.03  mov r10d,0x9f                                jne L11
    0.03  mov r11d,0x0                                 movzx r8d,BYTE PTR [rdi+rdx*1+0x2]
    0.03  cmp r10b,r8b                                 and r8d,0xffffffc0
    0.03  setb r11b                                    cmp r8b,0x80
    0.03  or r9d,r11d                                  jne L11
    0.03  cmp r9b,0x0                                  movzx r8d,BYTE PTR [rdi+rdx*1+0x3]
    0.03  je L14                                       and r8d,0xffffffc0
    0.03  mov r9d,0x0                                  cmp r8b,0x80
    0.03  cmp sil,0xed                                 jne L11
    0.03  setne r9b                                    cmp cl,0xf0
    0.03  mov esi,0x0                                  je L12
    0.03  cmp r8b,0xa0                                 cmp r9b,0x8f
    0.03  setb sil                                     jbe L8
    0.03  or r9d,esi                                   cmp cl,0xf4
    0.03  cmp r9b,0x0                                  je L11
    0.03  je L13                             L8:
    0.03  mov esi,0x3                                  add rdx,0x4
    0.03  jmp L24                                      jmp L2
L13:                                                   nop
          mov ecx,0x0                        L9:
          mov rax,rdx                                  cmp r8b,0x9f
          jmp L30                                      ja L6
L14:                                                   cs nop WORD PTR [rax+rax*1+0x0]
          mov ecx,0x0                        L10:
          mov rax,rdx                                  xor eax,eax
          jmp L30                            L11:
L15:                                                   ret
          mov ecx,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
          mov rax,rdx                        L12:
          jmp L30                                      cmp r9b,0x8f
L16:                                                   ja L8
          mov ecx,0x0                                  ret
          mov rax,rdx                                  nop
          jmp L30
L17:
          cmp sil,0xf5
          jae L23
          mov r11,r8
          and r11d,0xc0
          cmp r11b,0x80
          jne L22
          and r9d,0xc0
          cmp r9b,r11b
          jne L21
          and r10d,0xc0
          cmp r10b,r11b
          jne L20
          mov r9d,0x0
          cmp sil,0xf0
          setne r9b
          mov r10d,0x8f
          mov r11d,0x0
          cmp r10b,r8b
          setb r11b
          or r9d,r11d
          cmp r9b,0x0
          je L19
          mov r9d,0x0
          cmp sil,0xf4
          setne r9b
          mov esi,0x0
          cmp r8b,0x90
          setb sil
          or r9d,esi
          cmp r9b,0x0
          je L18
          mov esi,0x4
          jmp L24
L18:
          mov ecx,0x0
          mov rax,rdx
          jmp L30
L19:
          mov ecx,0x0
          mov rax,rdx
          jmp L30
L20:
          mov ecx,0x0
          mov rax,rdx
          jmp L30
L21:
          mov ecx,0x0
          mov rax,rdx
          jmp L30
L22:
          mov ecx,0x0
          mov rax,rdx
          jmp L30
L23:
          mov ecx,0x0
          mov rax,rdx
          jmp L30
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
          mov ecx,0x0
          mov rax,r8
          jmp L30
L28:
    0.88  mov r9,rdx
    0.88  sub r9,rax
    0.88  cmp rsi,r9
    0.88  ja L29
    0.88  mov rax,r8
    0.88  jmp L30
L29:
          mov ecx,0x0
          mov rax,r8
L30:
    0.88  cmp rax,rdx
    0.88  jb L2
L31:
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rcx
       ·  add rsp,0x8
       ·  ret
L32:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L32
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `62ec3948c61fd8be` for this machine code.
