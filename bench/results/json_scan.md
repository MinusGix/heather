# json_scan: branches that depend on each byte, with small loops behind them

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One comparison and then four, without a jump, for each byte of a number or word, to find where it ends. The compiler [asks the first one by itself](../../docs/native/compiler-design.md#one-word-against-many-numbers). Without it the program took 6.5 cycles. **This was written for older machine code, with 21.03 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 4.48 (4.25–4.96) | 2.91 (2.30–3.49) | 2.76 (2.40–3.33) | 3.05 (2.53–3.65) |
| 524,288 | 8.87 (8.63–9.45) | 7.97 (7.41–8.47) | 7.49 (7.17–7.96) | 7.85 (7.58–8.13) |
| 16,777,216 | 9.15 (9.00–11.21) | 8.07 (7.77–8.56) | 7.84 (7.60–8.51) | 8.53 (8.22–8.77) |
| instructions | 20.46 | 12.17 | 12.17 | 11.71 |
| bytes of code | 1150 | 398 | 391 | 355 |

## Heather

```heather
// Go through a text in JSON and count its values. `None` if a string has no end, or if the brackets don't match.
import std::word;

fn is_space(b: u8) → Bool { b == 32 || b == 10 || b == 13 || b == 9 }

// Whether `b` ends a number or a word such as `true`.
fn is_end(b: u8) → Bool { is_space(b) || b == 44 || b == 58 || b == 93 || b == 125 }

// The place of the quote that ends a string.
fn string_end(xs: List<u8>, n, i: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = i;
    while i < n && xs[i] != 34 {
        // After a backslash, the next byte doesn't end it.
        i := if xs[i] == 92 && i + 1 < n { i + 2 } else { i + 1 };
    }
    i
}

fn word_end(xs: List<u8>, n, i: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = i;
    while i < n && ! is_end(xs[i]) {
        i := i + 1;
    }
    i
}





fn json_scan(xs: List<u8>, n: u64, fits: n.toNat() <= len(xs)) → Option<u64> {
    let mut i: u64 = 0;
    let mut values: u64 = 0;
    // A bit for each open bracket, 1 for `{`, the last one lowest.
    let mut open: u64 = 0;
    let mut depth: u64 = 0;
    let mut good = true;
    while i < n {
        let b = xs[i];
        if is_space(b) || b == 44 || b == 58 {
            i := i + 1;
        } else if b == 34 {
            let end = string_end(xs, n, i + 1, fits);
            if i < end && end < n {
                values := values + 1;
                i := end + 1;
            } else {
                good := false;
                i := n;
            }
        } else if (b == 91 || b == 123) && depth < 64 {
            open := open << 1 | (if b == 123 { 1 } else { 0 });
            depth := depth + 1;
            values := values + 1;
            i := i + 1;
        } else if (b == 93 && open & 1 == 0 || b == 125 && open & 1 == 1) && 0 < depth {
            open := open >> 1;
            depth := depth - 1;
            i := i + 1;
        } else {
            let end = word_end(xs, n, i, fits);
            if i < end {
                values := values + 1;
                i := end;
            } else {
                good := false;
                i := n;
            }
        }
    }
    if good && depth == 0 { Some(values) } else { None }
}
```

## C

```c
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

static bool is_space(uint8_t b) { return b == ' ' || b == '\n' || b == '\r' || b == '\t'; }
static bool is_end(uint8_t b) { return is_space(b) || b == ',' || b == ':' || b == ']' || b == '}'; }

/* The number of values, or -1 if a string has no end or the brackets don't match. */
ptrdiff_t json_scan(const uint8_t *xs, size_t n) {
    size_t i = 0;
    ptrdiff_t values = 0;
    uint64_t open = 0;
    int depth = 0;
    while (i < n) {
        uint8_t b = xs[i];
        if (is_space(b) || b == ',' || b == ':') {
            i++;
        } else if (b == '"') {
            for (i++; i < n && xs[i] != '"'; i++) if (xs[i] == '\\' && i + 1 < n) i++;
            if (i >= n) return -1;
            values++;
            i++;
        } else if ((b == '[' || b == '{') && depth < 64) {
            open = open << 1 | (b == '{');
            depth++;
            values++;
            i++;
        } else if (((b == ']' && !(open & 1)) || (b == '}' && open & 1)) && depth > 0) {
            open >>= 1;
            depth--;
            i++;
        } else {
            size_t start = i;
            while (i < n && !is_end(xs[i])) i++;
            if (i == start) return -1;
            values++;
        }
    }
    return depth == 0 ? values : -1;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
          int3                                      ·  test rsi,rsi
          int3                                      ·  je L21
          int3                                      ·  xor r10d,r10d
          int3                                      ·  xor r11d,r11d
          int3                                      ·  xor r9d,r9d
          int3                                      ·  xor eax,eax
          int3                                      ·  movabs r8,0x100002600
          int3                                      ·  jmp L4
          int3                               L1:
          int3                                   0.15  bt r8,rdx
          int3                                   0.15  jae L8
          int3                               L2:
          int3                                   0.27  add rax,0x1
          int3                               L3:
          int3                                   0.37  cmp rax,rsi
          int3                                   0.37  jae L10
          int3                               L4:
L1:                                              0.39  movzx edx,BYTE PTR [rdi+rax*1]
       ·  sub rsp,0x10                           0.39  cmp dl,0x20
       ·  mov eax,0x0                            0.39  jbe L1
       ·  mov ecx,0x0                            0.25  cmp dl,0x2c
       ·  mov esi,0x0                            0.25  je L2
       ·  mov r8d,0x0                            0.18  cmp dl,0x3a
       ·  mov r9d,0x1                            0.18  je L2
       ·  mov QWORD PTR [rsp],r14                0.14  cmp dl,0x22
       ·  mov QWORD PTR [rsp+0x8],r15            0.14  jne L19
       ·  cmp rax,rdx                            0.06  lea rdx,[rax+0x1]
       ·  jae L26                                0.06  cmp rdx,rsi
L2:                                              0.06  jb L7
    0.39  movzx r10d,BYTE PTR [rdi+rax*1]              jmp L17
    0.39  cmp r10b,0x2c                                nop DWORD PTR [rax]
    0.39  jae L3                             L5:
    0.20  mov r11d,0x0                           0.37  mov rdx,rax
    0.20  cmp r10b,0x20                      L6:
    0.20  sete r11b                              0.38  cmp rdx,rsi
    0.20  mov r14d,0x0                           0.38  jae L17
    0.20  cmp r10b,0xa                       L7:
    0.20  sete r14b                              0.43  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.20  or r11d,r14d                           0.43  lea rax,[rdx+0x1]
    0.20  mov r14d,0x0                           0.43  cmp cl,0x22
    0.20  cmp r10b,0xd                           0.43  je L20
    0.20  sete r14b                              0.38  cmp cl,0x5c
    0.20  or r11d,r14d                           0.38  jne L5
    0.20  mov r14d,0x0                              ·  cmp rax,rsi
    0.20  cmp r10b,0x9                              ·  jae L17
    0.20  sete r14b                                 ·  add rdx,0x2
    0.20  or r11d,r14d                              ·  jmp L6
    0.20  cmp r11b,0x0                                 nop DWORD PTR [rax+0x0]
    0.20  je L4                              L8:
    0.15  add rax,0x1                            0.07  cmp dl,0x5d
    0.15  cmp rax,rdx                            0.07  je L11
    0.15  jb L2                                  0.06  cmp dl,0x7d
          jmp L26                                0.06  jne L12
L3:                                              0.01  test r11b,0x1
    0.19  mov r11d,0x0                           0.01  je L12
    0.19  cmp r10b,0x2c                      L9:
    0.19  sete r11b                              0.02  test r10d,r10d
    0.19  mov r14d,0x0                           0.02  jle L12
    0.19  cmp r10b,0x3a                          0.02  add rax,0x1
    0.19  sete r14b                              0.02  shr r11,1
    0.19  or r11d,r14d                           0.02  sub r10d,0x1
    0.19  cmp r11b,0x0                           0.02  cmp rax,rsi
    0.19  je L4                                  0.02  jb L4
    0.11  add rax,0x1                        L10:
    0.11  cmp rax,rdx                               ·  test r10d,r10d
    0.11  jb L2                                     ·  mov rax,0xffffffffffffffff
          jmp L26                                   ·  cmovne r9,rax
L4:                                                 ·  mov rax,r9
    0.14  cmp r10b,0x22                             ·  ret
    0.14  jne L13                                      nop DWORD PTR [rax+rax*1+0x0]
    0.06  lea r11,[rax+0x1]                  L11:
    0.06  cmp r11,rdx                            0.01  test r11b,0x1
    0.06  jae L9                                 0.01  je L9
L5:                                                    xchg ax,ax
    0.43  movzx r14d,BYTE PTR [rdi+r11*1]    L12:
    0.43  cmp r14b,r10b                          0.05  cmp rax,rsi
    0.43  je L8                                  0.05  jae L17
    0.38  cmp r14b,0x5c                          0.05  mov rdx,rax
    0.38  jne L7                                 0.05  nop DWORD PTR [rax+rax*1+0x0]
       ·  lea r14,[r11+0x1]                  L13:
       ·  cmp r14,rdx                            0.26  movzx ecx,BYTE PTR [rdi+rdx*1]
       ·  jae L6                                 0.26  cmp cl,0x20
       ·  add r11,0x2                            0.26  ja L15
       ·  cmp r11,rdx                                  bt r8,rcx
       ·  jb L5                                        jae L16
          jmp L9                             L14:
L6:                                              0.05  cmp rdx,rax
          mov r11,r14                            0.05  je L17
          cmp r11,rdx                            0.05  add r9,0x1
          jb L5                                  0.05  mov rax,rdx
          jmp L9                                 0.05  jmp L3
L7:                                          L15:
    0.37  add r11,0x1                            0.26  cmp cl,0x2c
    0.37  cmp r11,rdx                            0.26  je L14
    0.37  jb L5                                  0.22  cmp cl,0x3a
          jmp L9                                 0.22  je L14
L8:                                              0.22  and ecx,0xffffffdf
    0.06  mov r10,r11                            0.22  cmp cl,0x5d
    0.06  jmp L10                                0.22  je L14
L9:                                              0.21  nop WORD PTR [rax+rax*1+0x0]
          mov r10,r11                        L16:
L10:                                             0.21  add rdx,0x1
    0.06  cmp rax,r10                            0.21  cmp rsi,rdx
    0.06  jae L12                                0.21  jne L13
    0.06  cmp r10,rdx                                  jmp L14
    0.06  jae L11                                      nop DWORD PTR [rax+rax*1+0x0]
    0.06  lea rax,[r10+0x1]                  L17:
    0.06  add r8,0x1                                   mov r9,0xffffffffffffffff
    0.06  cmp rax,rdx                        L18:
    0.06  jb L2                                        mov rax,r9
          jmp L26                                      ret
L11:                                                   nop DWORD PTR [rax+rax*1+0x0]
          mov r9d,0x0                        L19:
          mov rax,rdx                            0.08  mov ecx,edx
          cmp rax,rdx                            0.08  and ecx,0xffffffdf
          jb L2                                  0.08  cmp cl,0x5b
          jmp L26                                0.08  jne L8
L12:                                             0.02  cmp r10d,0x3f
          mov r9d,0x0                            0.02  jg L12
          mov rax,rdx                            0.02  add r11,r11
          cmp rax,rdx                            0.02  cmp dl,0x7b
          jb L2                                  0.02  sete dl
          jmp L26                                0.02  add r10d,0x1
L13:                                             0.02  add r9,0x1
    0.08  mov r11d,0x0                           0.02  movzx edx,dl
    0.08  cmp r10b,0x5b                          0.02  or r11,rdx
    0.08  sete r11b                              0.02  jmp L2
    0.08  mov r14d,0x0                                 nop DWORD PTR [rax+rax*1+0x0]
    0.08  cmp r10b,0x7b                      L20:
    0.08  sete r14b                              0.06  add r9,0x1
    0.08  or r11d,r14d                           0.06  jmp L3
    0.08  mov r14d,0x0                       L21:
    0.08  cmp rcx,0x40                                 xor r9d,r9d
    0.08  setb r14b                                    jmp L18
    0.08  and r11d,r14d                                xchg ax,ax
    0.08  cmp r11b,0x0
    0.08  je L16
    0.02  cmp r10b,0x7b
    0.02  jne L14
    0.01  mov r10d,0x1
    0.01  jmp L15
L14:
    0.01  mov r10d,0x0
L15:
    0.02  add rax,0x1
    0.02  add r8,0x1
    0.02  shl rsi,1
    0.02  or rsi,r10
    0.02  add rcx,0x1
    0.02  cmp rax,rdx
    0.02  jb L2
          jmp L26
L16:
    0.07  mov r11,rsi
    0.07  and r11,0x1
    0.07  mov r14d,0x0
    0.07  cmp r10b,0x5d
    0.07  sete r14b
    0.07  mov r15d,0x0
    0.07  cmp r11,0x0
    0.07  sete r15b
    0.07  and r14d,r15d
    0.07  mov r15d,0x0
    0.07  cmp r10b,0x7d
    0.07  sete r15b
    0.07  mov r10d,0x0
    0.07  cmp r11,0x1
    0.07  sete r10b
    0.07  and r15d,r10d
    0.07  or r14d,r15d
    0.07  mov r10d,0x0
    0.07  cmp rcx,0x0
    0.07  seta r10b
    0.07  and r14d,r10d
    0.07  cmp r14b,0x0
    0.07  je L17
    0.02  add rax,0x1
    0.02  shr rsi,1
    0.02  sub rcx,0x1
    0.02  cmp rax,rdx
    0.02  jb L2
       ·  jmp L26
L17:
    0.05  mov r10,rax
    0.05  cmp rax,rdx
    0.05  jae L24
L18:
    0.26  movzx r11d,BYTE PTR [rdi+rax*1]
    0.26  cmp r11b,0x2c
    0.26  jae L19
          mov r14d,0x0
          cmp r11b,0x20
          sete r14b
          mov r15d,0x0
          cmp r11b,0xa
          sete r15b
          or r14d,r15d
          mov r15d,0x0
          cmp r11b,0xd
          sete r15b
          or r14d,r15d
          mov r15d,0x0
          cmp r11b,0x9
          sete r15b
          or r14d,r15d
          cmp r14b,0x0
          jne L20
          add rax,0x1
          cmp rax,rdx
          jb L18
          jmp L24
L19:
    0.26  mov r14d,0x0
    0.26  cmp r11b,0x2c
    0.26  sete r14b
    0.26  mov r15d,0x0
    0.26  cmp r11b,0x3a
    0.26  sete r15b
    0.26  or r14d,r15d
    0.26  mov r15d,0x0
    0.26  cmp r11b,0x5d
    0.26  sete r15b
    0.26  or r14d,r15d
    0.26  mov r15d,0x0
    0.26  cmp r11b,0x7d
    0.26  sete r15b
    0.26  or r14d,r15d
    0.26  cmp r14b,0x0
    0.26  jne L22
    0.21  add rax,0x1
    0.21  cmp rax,rdx
    0.21  jb L18
          jmp L24
L20:
          cmp r10,rax
          jae L21
          add r8,0x1
          cmp rax,rdx
          jb L2
          jmp L26
L21:
          mov r9d,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L26
L22:
    0.05  cmp r10,rax
    0.05  jae L23
    0.05  add r8,0x1
    0.05  cmp rax,rdx
    0.05  jb L2
          jmp L26
L23:
          mov r9d,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
          jmp L26
L24:
          cmp r10,rax
          jae L25
          add r8,0x1
          cmp rax,rdx
          jb L2
          jmp L26
L25:
          mov r9d,0x0
          mov rax,rdx
          cmp rax,rdx
          jb L2
L26:
       ·  cmp r9b,0x0
       ·  je L28
       ·  cmp rcx,0x0
       ·  jne L27
       ·  mov r14,QWORD PTR [rsp]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov rdx,r8
       ·  jmp L30
L27:
          mov r14,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L29
L28:
          mov r14,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
L29:
          mov eax,0x0
          add rsp,0x10
          ret
L30:
       ·  mov eax,0x1
       ·  add rsp,0x10
       ·  ret
L31:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L31
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          xchg ax,ax
```

`instructions` in bench/programs.toml is 20.46 for this machine code.
