# utf8_valid: many tests in a row

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop that asks first whether a byte is a letter by itself, as gcc does. What is left for a letter is a second jump: it goes to the test at the end of the round, and that goes back. With a copy of this test in its place, made by hand, it is 2.0 cycles in the first cache. **This was written for older machine code, with 8.64 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 1.71 (1.66–2.53) | 1.45 (1.25–2.04) | 1.34 (1.20–1.38) | 1.41 (1.17–1.89) |
| 524,288 | 5.06 (4.11–5.49) | 5.07 (4.84–5.25) | 5.08 (4.90–5.34) | 4.85 (4.26–5.07) |
| 16,777,216 | 5.62 (5.11–6.19) | 5.43 (5.15–5.61) | 5.67 (5.21–5.73) | 5.24 (4.67–5.63) |
| instructions | 7.64 | 6.74 | 6.74 | 7.25 |
| bytes of code | 977 | 303 | 303 | 244 |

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
          int3                                      ·  test rsi,rsi
          int3                                      ·  je L4
          int3                                      ·  xor edx,edx
          int3                                      ·  jmp L3
          int3                                         nop DWORD PTR [rax+0x0]
          int3                               L1:
          int3                                   0.78  add rdx,0x1
          int3                               L2:
          int3                                   0.81  cmp rdx,rsi
          int3                                   0.81  jae L4
          int3                               L3:
          int3                                   0.88  movzx ecx,BYTE PTR [rdi+rdx*1]
          int3                                   0.88  test cl,cl
          int3                                   0.88  jns L1
          int3                                   0.09  cmp cl,0xc1
          int3                                   0.09  jbe L10
          int3                                   0.09  mov rax,rsi
          int3                                   0.09  sub rax,rdx
          int3                                   0.09  cmp cl,0xdf
          int3                                   0.09  ja L5
          int3                                   0.06  cmp rax,0x1
          int3                                   0.06  je L10
          int3                                   0.06  movzx eax,BYTE PTR [rdi+rdx*1+0x1]
          int3                                   0.06  and eax,0xffffffc0
          int3                                   0.06  cmp al,0x80
          int3                                   0.06  jne L10
          int3                                   0.06  add rdx,0x2
          int3                                   0.06  cmp rdx,rsi
          int3                                   0.06  jb L3
          int3                               L4:
          int3                                      ·  mov eax,0x1
          int3                                      ·  ret
          int3                                         xchg ax,ax
          int3                               L5:
          int3                                   0.03  cmp cl,0xef
          int3                                   0.03  ja L7
          int3                                   0.03  cmp rax,0x2
          int3                                   0.03  jbe L10
          int3                                   0.03  movzx r8d,BYTE PTR [rdi+rdx*1+0x1]
          int3                                   0.03  mov eax,r8d
          int3                                   0.03  and eax,0xffffffc0
          int3                                   0.03  cmp al,0x80
          int3                                   0.03  jne L10
          int3                                   0.03  movzx eax,BYTE PTR [rdi+rdx*1+0x2]
          int3                                   0.03  and eax,0xffffffc0
L1:                                              0.03  cmp al,0x80
       ·  mov eax,0x0                            0.03  jne L10
       ·  mov ecx,0x1                            0.03  cmp cl,0xe0
       ·  cmp rax,rdx                            0.03  je L9
       ·  jae L27                                0.03  cmp cl,0xed
L2:                                              0.03  jne L6
    0.88  movzx esi,BYTE PTR [rdi+rax*1]               cmp r8b,0x9f
    0.88  cmp sil,0x80                                 ja L10
    0.88  jae L3                             L6:
    0.78  add rax,0x1                            0.03  add rdx,0x3
    0.78  cmp rax,rdx                            0.03  jmp L2
    0.78  jb L2                                        nop DWORD PTR [rax+0x0]
       ·  jmp L27                            L7:
L3:                                                    cmp rax,0x3
    0.09  cmp sil,0xc2                                 setbe al
    0.09  jae L4                                       cmp cl,0xf4
          mov ecx,0x0                                  seta r8b
          mov rax,rdx                                  or al,r8b
          cmp rax,rdx                                  jne L10
          jb L2                                        movzx r9d,BYTE PTR [rdi+rdx*1+0x1]
          jmp L27                                      mov r8d,r9d
L4:                                                    and r8d,0xffffffc0
    0.09  lea r8,[rax+0x1]                             cmp r8b,0x80
    0.09  cmp r8,rdx                                   jne L11
    0.09  jae L5                                       movzx r8d,BYTE PTR [rdi+rdx*1+0x2]
    0.09  movzx r8d,BYTE PTR [rdi+r8*1]                and r8d,0xffffffc0
    0.09  jmp L6                                       cmp r8b,0x80
L5:                                                    jne L11
          mov r8d,0x0                                  movzx r8d,BYTE PTR [rdi+rdx*1+0x3]
L6:                                                    and r8d,0xffffffc0
    0.09  cmp sil,0xe0                                 cmp r8b,0x80
    0.09  jae L9                                       jne L11
    0.06  and r8d,0xc0                                 cmp cl,0xf0
    0.06  cmp r8b,0x80                                 je L12
    0.06  jne L8                                       cmp r9b,0x8f
    0.06  mov rsi,rdx                                  jbe L8
    0.06  sub rsi,rax                                  cmp cl,0xf4
    0.06  cmp rsi,0x2                                  je L11
    0.06  jb L7                              L8:
    0.06  add rax,0x2                                  add rdx,0x4
    0.06  cmp rax,rdx                                  jmp L2
    0.06  jb L2                                        nop
          jmp L27                            L9:
L7:                                                    cmp r8b,0x9f
          mov ecx,0x0                                  ja L6
          mov rax,rdx                                  cs nop WORD PTR [rax+rax*1+0x0]
          cmp rax,rdx                        L10:
          jb L2                                        xor eax,eax
          jmp L27                            L11:
L8:                                                    ret
          mov ecx,0x0                                  nop DWORD PTR [rax+rax*1+0x0]
          mov rax,rdx                        L12:
          cmp rax,rdx                                  cmp r9b,0x8f
          jb L2                                        ja L8
          jmp L27                                      ret
L9:                                                    nop
    0.03  lea r9,[rax+0x2]
    0.03  cmp r9,rdx
    0.03  jae L10
    0.03  movzx r9d,BYTE PTR [rdi+r9*1]
    0.03  jmp L11
L10:
          mov r9d,0x0
L11:
    0.03  cmp sil,0xf0
    0.03  jae L17
    0.03  mov r10,r8
    0.03  and r10d,0xc0
    0.03  cmp r10b,0x80
    0.03  jne L16
    0.03  and r9d,0xc0
    0.03  cmp r9b,r10b
    0.03  jne L15
    0.03  mov r9d,0x0
    0.03  cmp sil,0xe0
    0.03  setne r9b
    0.03  mov r10d,0x0
    0.03  cmp r8b,0x9f
    0.03  seta r10b
    0.03  or r9d,r10d
    0.03  cmp r9b,0x0
    0.03  je L14
    0.03  mov r9d,0x0
    0.03  cmp sil,0xed
    0.03  setne r9b
    0.03  mov esi,0x0
    0.03  cmp r8b,0xa0
    0.03  setb sil
    0.03  or r9d,esi
    0.03  cmp r9b,0x0
    0.03  je L13
    0.03  mov rsi,rdx
    0.03  sub rsi,rax
    0.03  cmp rsi,0x3
    0.03  jb L12
    0.03  add rax,0x3
    0.03  cmp rax,rdx
    0.03  jb L2
          jmp L27
L12:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L13:
          mov ecx,0x0
          cmp r8b,0xa0
          setb cl
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L14:
          mov ecx,0x0
          cmp r8b,0x9f
          seta cl
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L15:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L16:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L17:
          cmp sil,0xf5
          jae L26
          lea r10,[rax+0x3]
          cmp r10,rdx
          jae L18
          movzx r10d,BYTE PTR [rdi+r10*1]
          jmp L19
L18:
          mov r10d,0x0
L19:
          mov r11,r8
          and r11d,0xc0
          cmp r11b,0x80
          jne L25
          and r9d,0xc0
          cmp r9b,r11b
          jne L24
          and r10d,0xc0
          cmp r10b,r11b
          jne L23
          mov r9d,0x0
          cmp sil,0xf0
          setne r9b
          mov r10d,0x0
          cmp r8b,0x8f
          seta r10b
          or r9d,r10d
          cmp r9b,0x0
          je L22
          mov r9d,0x0
          cmp sil,0xf4
          setne r9b
          mov esi,0x0
          cmp r8b,0x90
          setb sil
          or r9d,esi
          cmp r9b,0x0
          je L21
          mov rsi,rdx
          sub rsi,rax
          cmp rsi,0x4
          jb L20
          add rax,0x4
          cmp rax,rdx
          jb L2
          jmp L27
L20:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L21:
          mov ecx,0x0
          cmp r8b,0x90
          setb cl
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L22:
          mov ecx,0x0
          cmp r8b,0x8f
          seta cl
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L23:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L24:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L25:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L27
L26:
          mov ecx,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
L27:
       ·  mov rax,rcx
       ·  ret
L28:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L28
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 7.64 for this machine code.
