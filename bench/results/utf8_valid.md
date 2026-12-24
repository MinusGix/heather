# utf8_valid: many tests in a row

2026-12-24 04:50 UTC, commit 23cbfd8b1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself. gcc asks that first, and needs 7 instructions for a byte where we need 150.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 29.23 (40.07) | 1.33 (1.68) | 1.32 (1.95) | 1.29 (1.50) |
| 524,288 | 33.02 (50.63) | 4.97 (5.01) | 5.04 (5.18) | 4.99 (5.07) |
| 16,777,216 | 33.61 (35.20) | 5.34 (5.55) | 5.54 (5.60) | 5.37 (5.70) |
| instructions | 150.13 | 6.74 | 6.74 | 7.25 |
| bytes of code | 2229 | 303 | 303 | 244 |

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
       ·  sub rsp,0x10                              ·  je L4
       ·  mov rax,0x0                               ·  xor edx,edx
L2:                                                 ·  jmp L3
    0.88  cmp rax,rdx                                  nop DWORD PTR [rax+0x0]
    0.88  jae L21                            L1:
    0.88  movzx ecx,BYTE PTR [rdi+rax*1]         0.78  add rdx,0x1
    0.88  mov rsi,rax                        L2:
    0.88  add rsi,0x1                            0.81  cmp rdx,rsi
    0.88  cmp rsi,rdx                            0.81  jae L4
    0.88  jae L3                             L3:
    0.88  movzx esi,BYTE PTR [rdi+rsi*1]         0.88  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.88  jmp L4                                 0.88  test cl,cl
L3:                                              0.88  jns L1
       ·  mov rsi,0x0                            0.09  cmp cl,0xc1
L4:                                              0.09  jbe L10
    0.88  mov r8,rax                             0.09  mov rax,rsi
    0.88  add r8,0x2                             0.09  sub rax,rdx
    0.88  cmp r8,rdx                             0.09  cmp cl,0xdf
    0.88  jae L5                                 0.09  ja L5
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]          0.06  cmp rax,0x1
    0.88  jmp L6                                 0.06  je L10
L5:                                              0.06  movzx eax,BYTE PTR [rdi+rdx*1+0x1]
       ·  mov r8,0x0                             0.06  and eax,0xffffffc0
L6:                                              0.06  cmp al,0x80
    0.88  mov r9,rax                             0.06  jne L10
    0.88  add r9,0x3                             0.06  add rdx,0x2
    0.88  cmp r9,rdx                             0.06  cmp rdx,rsi
    0.88  jae L7                                 0.06  jb L3
    0.87  movzx r9d,BYTE PTR [rdi+r9*1]      L4:
    0.87  jmp L8                                    ·  mov eax,0x1
L7:                                                 ·  ret
       ·  mov r9,0x0                                   xchg ax,ax
L8:                                          L5:
    0.88  cmp cl,0x80                            0.03  cmp cl,0xef
    0.88  jae L9                                 0.03  ja L7
    0.78  mov rcx,0x1                            0.03  cmp rax,0x2
    0.78  jmp L17                                0.03  jbe L10
L9:                                              0.03  movzx r8d,BYTE PTR [rdi+rdx*1+0x1]
    0.09  cmp cl,0xc2                            0.03  mov eax,r8d
    0.09  jae L10                                0.03  and eax,0xffffffc0
          mov rcx,0x0                            0.03  cmp al,0x80
          jmp L17                                0.03  jne L10
L10:                                             0.03  movzx eax,BYTE PTR [rdi+rdx*1+0x2]
    0.09  cmp cl,0xe0                            0.03  and eax,0xffffffc0
    0.09  jae L12                                0.03  cmp al,0x80
    0.06  and esi,0xc0                           0.03  jne L10
    0.06  cmp sil,0x80                           0.03  cmp cl,0xe0
    0.06  jne L11                                0.03  je L9
    0.06  mov rcx,0x2                            0.03  cmp cl,0xed
    0.06  jmp L17                                0.03  jne L6
L11:                                                   cmp r8b,0x9f
          mov rcx,0x0                                  ja L10
          jmp L17                            L6:
L12:                                             0.03  add rdx,0x3
    0.03  cmp cl,0xf0                            0.03  jmp L2
    0.03  jae L14                                      nop DWORD PTR [rax+0x0]
    0.03  mov r9,rsi                         L7:
    0.03  and r9d,0xc0                                 cmp rax,0x3
    0.03  and r8d,0xc0                                 setbe al
    0.03  mov r10,0x0                                  cmp cl,0xf4
    0.03  cmp r9b,0x80                                 seta r8b
    0.03  sete r10b                                    or al,r8b
    0.03  mov r9,0x0                                   jne L10
    0.03  cmp r8b,0x80                                 movzx r9d,BYTE PTR [rdi+rdx*1+0x1]
    0.03  sete r9b                                     mov r8d,r9d
    0.03  and r10d,r9d                                 and r8d,0xffffffc0
    0.03  mov r8,0x0                                   cmp r8b,0x80
    0.03  cmp cl,0xe0                                  jne L11
    0.03  setne r8b                                    movzx r8d,BYTE PTR [rdi+rdx*1+0x2]
    0.03  mov r9,0x9f                                  and r8d,0xffffffc0
    0.03  mov r11,0x0                                  cmp r8b,0x80
    0.03  cmp r9b,sil                                  jne L11
    0.03  setb r11b                                    movzx r8d,BYTE PTR [rdi+rdx*1+0x3]
    0.03  or r8d,r11d                                  and r8d,0xffffffc0
    0.03  and r10d,r8d                                 cmp r8b,0x80
    0.03  mov r8,0x0                                   jne L11
    0.03  cmp cl,0xed                                  cmp cl,0xf0
    0.03  setne r8b                                    je L12
    0.03  mov rcx,0x0                                  cmp r9b,0x8f
    0.03  cmp sil,0xa0                                 jbe L8
    0.03  setb cl                                      cmp cl,0xf4
    0.03  or r8d,ecx                                   je L11
    0.03  and r10d,r8d                       L8:
    0.03  cmp r10b,0x0                                 add rdx,0x4
    0.03  je L13                                       jmp L2
    0.03  mov rcx,0x3                                  nop
    0.03  jmp L17                            L9:
L13:                                                   cmp r8b,0x9f
          mov rcx,0x0                                  ja L6
          jmp L17                                      cs nop WORD PTR [rax+rax*1+0x0]
L14:                                         L10:
          cmp cl,0xf5                                  xor eax,eax
          jae L16                            L11:
          mov r10,rsi                                  ret
          and r10d,0xc0                                nop DWORD PTR [rax+rax*1+0x0]
          and r8d,0xc0                       L12:
          mov r11,0x0                                  cmp r9b,0x8f
          cmp r10b,0x80                                ja L8
          sete r11b                                    ret
          mov r10,0x0                                  nop
          cmp r8b,0x80
          sete r10b
          and r11d,r10d
          and r9d,0xc0
          mov r8,0x0
          cmp r9b,0x80
          sete r8b
          and r11d,r8d
          mov r8,0x0
          cmp cl,0xf0
          setne r8b
          mov r9,0x8f
          mov r10,0x0
          cmp r9b,sil
          setb r10b
          or r8d,r10d
          and r11d,r8d
          mov r8,0x0
          cmp cl,0xf4
          setne r8b
          mov rcx,0x0
          cmp sil,0x90
          setb cl
          or r8d,ecx
          and r11d,r8d
          cmp r11b,0x0
          je L15
          mov rcx,0x4
          jmp L17
L15:
          mov rcx,0x0
          jmp L17
L16:
          mov rcx,0x0
L17:
    0.88  mov rsi,rdx
    0.88  sub rsi,rax
    0.88  mov r8,0x0
    0.88  mov r9,0x0
    0.88  cmp r8,rcx
    0.88  setb r9b
    0.88  mov r8,0x0
    0.88  cmp rcx,rsi
    0.88  setbe r8b
    0.88  and r9d,r8d
    0.88  cmp r9b,0x0
    0.88  je L18
    0.88  mov rsi,rax
    0.88  add rsi,rcx
    0.88  jmp L19
L18:
          mov rsi,rdx
L19:
    0.88  mov r8,rdx
    0.88  sub r8,rax
    0.88  mov r9,0x0
    0.88  mov r10,0x0
    0.88  cmp r9,rcx
    0.88  setb r10b
    0.88  mov r9,0x0
    0.88  cmp rcx,r8
    0.88  setbe r9b
    0.88  and r10d,r9d
    0.88  cmp r10b,0x0
    0.88  je L20
    0.88  add rax,rcx
L20:
    0.88  mov rax,rsi
    0.88  jmp L2
L21:
       ·  mov rax,0x0
L22:
    0.88  cmp rax,rdx
    0.88  jae L41
    0.88  movzx ecx,BYTE PTR [rdi+rax*1]
    0.88  mov rsi,rax
    0.88  add rsi,0x1
    0.88  cmp rsi,rdx
    0.88  jae L23
    0.88  movzx esi,BYTE PTR [rdi+rsi*1]
    0.88  jmp L24
L23:
       ·  mov rsi,0x0
L24:
    0.88  mov r8,rax
    0.88  add r8,0x2
    0.88  cmp r8,rdx
    0.88  jae L25
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]
    0.88  jmp L26
L25:
       ·  mov r8,0x0
L26:
    0.88  mov r9,rax
    0.88  add r9,0x3
    0.88  cmp r9,rdx
    0.88  jae L27
    0.87  movzx r9d,BYTE PTR [rdi+r9*1]
    0.87  jmp L28
L27:
       ·  mov r9,0x0
L28:
    0.88  cmp cl,0x80
    0.88  jae L29
    0.78  mov rcx,0x1
    0.78  jmp L37
L29:
    0.09  cmp cl,0xc2
    0.09  jae L30
          mov rcx,0x0
          jmp L37
L30:
    0.09  cmp cl,0xe0
    0.09  jae L32
    0.06  and esi,0xc0
    0.06  cmp sil,0x80
    0.06  jne L31
    0.06  mov rcx,0x2
    0.06  jmp L37
L31:
          mov rcx,0x0
          jmp L37
L32:
    0.03  cmp cl,0xf0
    0.03  jae L34
    0.03  mov r9,rsi
    0.03  and r9d,0xc0
    0.03  and r8d,0xc0
    0.03  mov r10,0x0
    0.03  cmp r9b,0x80
    0.03  sete r10b
    0.03  mov r9,0x0
    0.03  cmp r8b,0x80
    0.03  sete r9b
    0.03  and r10d,r9d
    0.03  mov r8,0x0
    0.03  cmp cl,0xe0
    0.03  setne r8b
    0.03  mov r9,0x9f
    0.03  mov r11,0x0
    0.03  cmp r9b,sil
    0.03  setb r11b
    0.03  or r8d,r11d
    0.03  and r10d,r8d
    0.03  mov r8,0x0
    0.03  cmp cl,0xed
    0.03  setne r8b
    0.03  mov rcx,0x0
    0.03  cmp sil,0xa0
    0.03  setb cl
    0.03  or r8d,ecx
    0.03  and r10d,r8d
    0.03  cmp r10b,0x0
    0.03  je L33
    0.03  mov rcx,0x3
    0.03  jmp L37
L33:
          mov rcx,0x0
          jmp L37
L34:
          cmp cl,0xf5
          jae L36
          mov r10,rsi
          and r10d,0xc0
          and r8d,0xc0
          mov r11,0x0
          cmp r10b,0x80
          sete r11b
          mov r10,0x0
          cmp r8b,0x80
          sete r10b
          and r11d,r10d
          and r9d,0xc0
          mov r8,0x0
          cmp r9b,0x80
          sete r8b
          and r11d,r8d
          mov r8,0x0
          cmp cl,0xf0
          setne r8b
          mov r9,0x8f
          mov r10,0x0
          cmp r9b,sil
          setb r10b
          or r8d,r10d
          and r11d,r8d
          mov r8,0x0
          cmp cl,0xf4
          setne r8b
          mov rcx,0x0
          cmp sil,0x90
          setb cl
          or r8d,ecx
          and r11d,r8d
          cmp r11b,0x0
          je L35
          mov rcx,0x4
          jmp L37
L35:
          mov rcx,0x0
          jmp L37
L36:
          mov rcx,0x0
L37:
    0.88  mov rsi,rdx
    0.88  sub rsi,rax
    0.88  mov r8,0x0
    0.88  mov r9,0x0
    0.88  cmp r8,rcx
    0.88  setb r9b
    0.88  mov r8,0x0
    0.88  cmp rcx,rsi
    0.88  setbe r8b
    0.88  and r9d,r8d
    0.88  cmp r9b,0x0
    0.88  je L38
    0.88  mov rsi,rax
    0.88  add rsi,rcx
    0.88  jmp L39
L38:
          mov rsi,rdx
L39:
    0.88  mov r8,rdx
    0.88  sub r8,rax
    0.88  mov r9,0x0
    0.88  mov r10,0x0
    0.88  cmp r9,rcx
    0.88  setb r10b
    0.88  mov r9,0x0
    0.88  cmp rcx,r8
    0.88  setbe r9b
    0.88  and r10d,r9d
    0.88  cmp r10b,0x0
    0.88  je L40
    0.88  add rax,rcx
L40:
    0.88  mov rax,rsi
    0.88  jmp L22
L41:
       ·  mov rax,0x0
       ·  mov rcx,0x1
L42:
    0.88  cmp rax,rdx
    0.88  jae L62
    0.88  movzx esi,BYTE PTR [rdi+rax*1]
    0.88  mov r8,rax
    0.88  add r8,0x1
    0.88  cmp r8,rdx
    0.88  jae L43
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]
    0.88  jmp L44
L43:
       ·  mov r8,0x0
L44:
    0.88  mov r9,rax
    0.88  add r9,0x2
    0.88  cmp r9,rdx
    0.88  jae L45
    0.88  movzx r9d,BYTE PTR [rdi+r9*1]
    0.88  jmp L46
L45:
       ·  mov r9,0x0
L46:
    0.88  mov r10,rax
    0.88  add r10,0x3
    0.88  cmp r10,rdx
    0.88  jae L47
    0.87  movzx r10d,BYTE PTR [rdi+r10*1]
    0.87  jmp L48
L47:
       ·  mov r10,0x0
L48:
    0.88  cmp sil,0x80
    0.88  jae L49
    0.78  mov rsi,0x1
    0.78  jmp L57
L49:
    0.09  cmp sil,0xc2
    0.09  jae L50
          mov rsi,0x0
          jmp L57
L50:
    0.09  cmp sil,0xe0
    0.09  jae L52
    0.06  and r8d,0xc0
    0.06  cmp r8b,0x80
    0.06  jne L51
    0.06  mov rsi,0x2
    0.06  jmp L57
L51:
          mov rsi,0x0
          jmp L57
L52:
    0.03  cmp sil,0xf0
    0.03  jae L54
    0.03  mov r10,r8
    0.03  and r10d,0xc0
    0.03  and r9d,0xc0
    0.03  mov r11,0x0
    0.03  cmp r10b,0x80
    0.03  sete r11b
    0.03  mov r10,0x0
    0.03  cmp r9b,0x80
    0.03  sete r10b
    0.03  and r11d,r10d
    0.03  mov r9,0x0
    0.03  cmp sil,0xe0
    0.03  setne r9b
    0.03  mov r10,0x9f
    0.03  mov QWORD PTR [rsp+0x8],rcx
    0.03  mov rcx,0x0
    0.03  cmp r10b,r8b
    0.03  setb cl
    0.03  or r9d,ecx
    0.03  and r11d,r9d
    0.03  mov rcx,0x0
    0.03  cmp sil,0xed
    0.03  setne cl
    0.03  mov rsi,0x0
    0.03  cmp r8b,0xa0
    0.03  setb sil
    0.03  or ecx,esi
    0.03  and r11d,ecx
    0.03  cmp r11b,0x0
    0.03  je L53
    0.03  mov rsi,0x3
    0.03  mov rcx,QWORD PTR [rsp+0x8]
    0.03  jmp L57
L53:
          mov rsi,0x0
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L57
L54:
          cmp sil,0xf5
          jae L56
          mov r11,r8
          and r11d,0xc0
          and r9d,0xc0
          mov QWORD PTR [rsp+0x8],rcx
          mov rcx,0x0
          cmp r11b,0x80
          sete cl
          mov r11,0x0
          cmp r9b,0x80
          sete r11b
          and ecx,r11d
          and r10d,0xc0
          mov r9,0x0
          cmp r10b,0x80
          sete r9b
          and ecx,r9d
          mov r9,0x0
          cmp sil,0xf0
          setne r9b
          mov r10,0x8f
          mov r11,0x0
          cmp r10b,r8b
          setb r11b
          or r9d,r11d
          and ecx,r9d
          mov r9,0x0
          cmp sil,0xf4
          setne r9b
          mov rsi,0x0
          cmp r8b,0x90
          setb sil
          or r9d,esi
          and ecx,r9d
          cmp cl,0x0
          je L55
          mov rsi,0x4
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L57
L55:
          mov rsi,0x0
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L57
L56:
          mov rsi,0x0
L57:
    0.88  mov r8,rdx
    0.88  sub r8,rax
    0.88  mov r9,0x0
    0.88  mov r10,0x0
    0.88  cmp r9,rsi
    0.88  setb r10b
    0.88  mov r9,0x0
    0.88  cmp rsi,r8
    0.88  setbe r9b
    0.88  and r10d,r9d
    0.88  cmp r10b,0x0
    0.88  je L58
    0.88  mov r8,rax
    0.88  add r8,rsi
    0.88  jmp L59
L58:
          mov r8,rdx
L59:
    0.88  mov r9,rdx
    0.88  sub r9,rax
    0.88  mov r10,0x0
    0.88  mov r11,0x0
    0.88  cmp r10,rsi
    0.88  setb r11b
    0.88  mov r10,0x0
    0.88  cmp rsi,r9
    0.88  setbe r10b
    0.88  and r11d,r10d
    0.88  cmp r11b,0x0
    0.88  je L60
    0.88  add rax,rsi
    0.88  jmp L61
L60:
          mov rcx,0x0
L61:
    0.88  mov rax,r8
    0.88  jmp L42
L62:
       ·  mov rax,rcx
       ·  add rsp,0x10
       ·  ret
L63:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L63
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`code` in bench/programs.toml is `583974817cb48ac4` for this machine code.
