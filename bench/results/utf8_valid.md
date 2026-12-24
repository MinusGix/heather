# utf8_valid: many tests in a row

2026-12-24 01:58 UTC, commit 3f2aa1b62  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Two loops, and each loads four bytes, with a test for each, before it asks whether the first is a letter by itself. gcc asks that first, and needs 7 instructions for a byte where we need 150.

Cycles for one byte: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 30.26 (31.60) | 1.10 (1.23) | 1.10 (1.27) | 1.12 (1.24) |
| 524,288 | 33.35 (35.85) | 4.56 (4.85) | 4.76 (5.23) | 4.82 (5.30) |
| 16,777,216 | 35.93 (40.24) | 5.32 (5.64) | 5.45 (5.52) | 5.25 (5.65) |
| instructions | 150.12 | 6.74 | 6.74 | 7.25 |
| bytes of code | 2199 | 303 | 303 | 244 |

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
       ·  sub rsp,0x10                              ·  test rsi,rsi
       ·  mov rax,0x0                               ·  je L4
L1:                                                 ·  xor edx,edx
    0.88  cmp rax,rdx                               ·  jmp L3
    0.88  jae L20                                      nop DWORD PTR [rax+0x0]
    0.88  movzx ecx,BYTE PTR [rdi+rax*1]     L1:
    0.88  mov rsi,rax                            0.78  add rdx,0x1
    0.88  add rsi,0x1                        L2:
    0.88  cmp rsi,rdx                            0.81  cmp rdx,rsi
    0.88  jae L2                                 0.81  jae L4
    0.88  movzx esi,BYTE PTR [rdi+rsi*1]     L3:
    0.88  jmp L3                                 0.88  movzx ecx,BYTE PTR [rdi+rdx*1]
L2:                                              0.88  test cl,cl
       ·  mov rsi,0x0                            0.88  jns L1
L3:                                              0.09  cmp cl,0xc1
    0.88  mov r8,rax                             0.09  jbe L10
    0.88  add r8,0x2                             0.09  mov rax,rsi
    0.88  cmp r8,rdx                             0.09  sub rax,rdx
    0.88  jae L4                                 0.09  cmp cl,0xdf
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]          0.09  ja L5
    0.88  jmp L5                                 0.06  cmp rax,0x1
L4:                                              0.06  je L10
       ·  mov r8,0x0                             0.06  movzx eax,BYTE PTR [rdi+rdx*1+0x1]
L5:                                              0.06  and eax,0xffffffc0
    0.88  mov r9,rax                             0.06  cmp al,0x80
    0.88  add r9,0x3                             0.06  jne L10
    0.88  cmp r9,rdx                             0.06  add rdx,0x2
    0.88  jae L6                                 0.06  cmp rdx,rsi
    0.87  movzx r9d,BYTE PTR [rdi+r9*1]          0.06  jb L3
    0.87  jmp L7                             L4:
L6:                                                 ·  mov eax,0x1
       ·  mov r9,0x0                                ·  ret
L7:                                                    xchg ax,ax
    0.88  cmp cl,0x80                        L5:
    0.88  jae L8                                 0.03  cmp cl,0xef
    0.78  mov rcx,0x1                            0.03  ja L7
    0.78  jmp L16                                0.03  cmp rax,0x2
L8:                                              0.03  jbe L10
    0.09  cmp cl,0xc2                            0.03  movzx r8d,BYTE PTR [rdi+rdx*1+0x1]
    0.09  jae L9                                 0.03  mov eax,r8d
          mov rcx,0x0                            0.03  and eax,0xffffffc0
          jmp L16                                0.03  cmp al,0x80
L9:                                              0.03  jne L10
    0.09  cmp cl,0xe0                            0.03  movzx eax,BYTE PTR [rdi+rdx*1+0x2]
    0.09  jae L11                                0.03  and eax,0xffffffc0
    0.06  and esi,0xc0                           0.03  cmp al,0x80
    0.06  cmp sil,0x80                           0.03  jne L10
    0.06  jne L10                                0.03  cmp cl,0xe0
    0.06  mov rcx,0x2                            0.03  je L9
    0.06  jmp L16                                0.03  cmp cl,0xed
L10:                                             0.03  jne L6
          mov rcx,0x0                                  cmp r8b,0x9f
          jmp L16                                      ja L10
L11:                                         L6:
    0.03  cmp cl,0xf0                            0.03  add rdx,0x3
    0.03  jae L13                                0.03  jmp L2
    0.03  mov r9,rsi                                   nop DWORD PTR [rax+0x0]
    0.03  and r9d,0xc0                       L7:
    0.03  and r8d,0xc0                                 cmp rax,0x3
    0.03  mov r10,0x0                                  setbe al
    0.03  cmp r9b,0x80                                 cmp cl,0xf4
    0.03  sete r10b                                    seta r8b
    0.03  mov r9,0x0                                   or al,r8b
    0.03  cmp r8b,0x80                                 jne L10
    0.03  sete r9b                                     movzx r9d,BYTE PTR [rdi+rdx*1+0x1]
    0.03  and r10d,r9d                                 mov r8d,r9d
    0.03  mov r8,0x0                                   and r8d,0xffffffc0
    0.03  cmp cl,0xe0                                  cmp r8b,0x80
    0.03  setne r8b                                    jne L11
    0.03  mov r9,0x9f                                  movzx r8d,BYTE PTR [rdi+rdx*1+0x2]
    0.03  mov r11,0x0                                  and r8d,0xffffffc0
    0.03  cmp r9b,sil                                  cmp r8b,0x80
    0.03  setb r11b                                    jne L11
    0.03  or r8d,r11d                                  movzx r8d,BYTE PTR [rdi+rdx*1+0x3]
    0.03  and r10d,r8d                                 and r8d,0xffffffc0
    0.03  mov r8,0x0                                   cmp r8b,0x80
    0.03  cmp cl,0xed                                  jne L11
    0.03  setne r8b                                    cmp cl,0xf0
    0.03  mov rcx,0x0                                  je L12
    0.03  cmp sil,0xa0                                 cmp r9b,0x8f
    0.03  setb cl                                      jbe L8
    0.03  or r8d,ecx                                   cmp cl,0xf4
    0.03  and r10d,r8d                                 je L11
    0.03  cmp r10b,0x0                       L8:
    0.03  je L12                                       add rdx,0x4
    0.03  mov rcx,0x3                                  jmp L2
    0.03  jmp L16                                      nop
L12:                                         L9:
          mov rcx,0x0                                  cmp r8b,0x9f
          jmp L16                                      ja L6
L13:                                                   cs nop WORD PTR [rax+rax*1+0x0]
          cmp cl,0xf5                        L10:
          jae L15                                      xor eax,eax
          mov r10,rsi                        L11:
          and r10d,0xc0                                ret
          and r8d,0xc0                                 nop DWORD PTR [rax+rax*1+0x0]
          mov r11,0x0                        L12:
          cmp r10b,0x80                                cmp r9b,0x8f
          sete r11b                                    ja L8
          mov r10,0x0                                  ret
          cmp r8b,0x80                                 nop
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
          je L14
          mov rcx,0x4
          jmp L16
L14:
          mov rcx,0x0
          jmp L16
L15:
          mov rcx,0x0
L16:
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
    0.88  je L17
    0.88  mov rsi,rax
    0.88  add rsi,rcx
    0.88  jmp L18
L17:
          mov rsi,rdx
L18:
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
    0.88  je L19
    0.88  add rax,rcx
L19:
    0.88  mov rax,rsi
    0.88  jmp L1
L20:
       ·  mov rax,0x0
L21:
    0.88  cmp rax,rdx
    0.88  jae L40
    0.88  movzx ecx,BYTE PTR [rdi+rax*1]
    0.88  mov rsi,rax
    0.88  add rsi,0x1
    0.88  cmp rsi,rdx
    0.88  jae L22
    0.88  movzx esi,BYTE PTR [rdi+rsi*1]
    0.88  jmp L23
L22:
       ·  mov rsi,0x0
L23:
    0.88  mov r8,rax
    0.88  add r8,0x2
    0.88  cmp r8,rdx
    0.88  jae L24
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]
    0.88  jmp L25
L24:
       ·  mov r8,0x0
L25:
    0.88  mov r9,rax
    0.88  add r9,0x3
    0.88  cmp r9,rdx
    0.88  jae L26
    0.87  movzx r9d,BYTE PTR [rdi+r9*1]
    0.87  jmp L27
L26:
       ·  mov r9,0x0
L27:
    0.88  cmp cl,0x80
    0.88  jae L28
    0.78  mov rcx,0x1
    0.78  jmp L36
L28:
    0.09  cmp cl,0xc2
    0.09  jae L29
          mov rcx,0x0
          jmp L36
L29:
    0.09  cmp cl,0xe0
    0.09  jae L31
    0.06  and esi,0xc0
    0.06  cmp sil,0x80
    0.06  jne L30
    0.06  mov rcx,0x2
    0.06  jmp L36
L30:
          mov rcx,0x0
          jmp L36
L31:
    0.03  cmp cl,0xf0
    0.03  jae L33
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
    0.03  je L32
    0.03  mov rcx,0x3
    0.03  jmp L36
L32:
          mov rcx,0x0
          jmp L36
L33:
          cmp cl,0xf5
          jae L35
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
          je L34
          mov rcx,0x4
          jmp L36
L34:
          mov rcx,0x0
          jmp L36
L35:
          mov rcx,0x0
L36:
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
    0.88  je L37
    0.88  mov rsi,rax
    0.88  add rsi,rcx
    0.88  jmp L38
L37:
          mov rsi,rdx
L38:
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
    0.88  je L39
    0.88  add rax,rcx
L39:
    0.88  mov rax,rsi
    0.88  jmp L21
L40:
       ·  mov rax,0x0
       ·  mov rcx,0x1
L41:
    0.88  cmp rax,rdx
    0.88  jae L61
    0.88  movzx esi,BYTE PTR [rdi+rax*1]
    0.88  mov r8,rax
    0.88  add r8,0x1
    0.88  cmp r8,rdx
    0.88  jae L42
    0.88  movzx r8d,BYTE PTR [rdi+r8*1]
    0.88  jmp L43
L42:
       ·  mov r8,0x0
L43:
    0.88  mov r9,rax
    0.88  add r9,0x2
    0.88  cmp r9,rdx
    0.88  jae L44
    0.88  movzx r9d,BYTE PTR [rdi+r9*1]
    0.88  jmp L45
L44:
       ·  mov r9,0x0
L45:
    0.88  mov r10,rax
    0.88  add r10,0x3
    0.88  cmp r10,rdx
    0.88  jae L46
    0.87  movzx r10d,BYTE PTR [rdi+r10*1]
    0.87  jmp L47
L46:
       ·  mov r10,0x0
L47:
    0.88  cmp sil,0x80
    0.88  jae L48
    0.78  mov rsi,0x1
    0.78  jmp L56
L48:
    0.09  cmp sil,0xc2
    0.09  jae L49
          mov rsi,0x0
          jmp L56
L49:
    0.09  cmp sil,0xe0
    0.09  jae L51
    0.06  and r8d,0xc0
    0.06  cmp r8b,0x80
    0.06  jne L50
    0.06  mov rsi,0x2
    0.06  jmp L56
L50:
          mov rsi,0x0
          jmp L56
L51:
    0.03  cmp sil,0xf0
    0.03  jae L53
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
    0.03  je L52
    0.03  mov rsi,0x3
    0.03  mov rcx,QWORD PTR [rsp+0x8]
    0.03  jmp L56
L52:
          mov rsi,0x0
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L56
L53:
          cmp sil,0xf5
          jae L55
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
          je L54
          mov rsi,0x4
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L56
L54:
          mov rsi,0x0
          mov rcx,QWORD PTR [rsp+0x8]
          jmp L56
L55:
          mov rsi,0x0
L56:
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
    0.88  je L57
    0.88  mov r8,rax
    0.88  add r8,rsi
    0.88  jmp L58
L57:
          mov r8,rdx
L58:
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
    0.88  je L59
    0.88  add rax,rsi
    0.88  jmp L60
L59:
          mov rcx,0x0
L60:
    0.88  mov rax,r8
    0.88  jmp L41
L61:
       ·  mov rax,rcx
       ·  add rsp,0x10
       ·  ret
          nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `4d7af4c8fe3b6683` for this machine code.
