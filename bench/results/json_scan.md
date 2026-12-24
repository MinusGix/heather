# json_scan: branches that depend on each byte, with small loops behind them

2026-12-24 22:33 UTC, commit 4b5743dd6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One comparison and then four, without a jump, for each byte of a number or word, to find where it ends. The compiler [asks the first one by itself](../../docs/native/compiler-design.md#one-word-against-many-numbers). Without it the program took 6.5 cycles. **This was written for older machine code, with 21.03 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 4.59 (4.15–5.67) | 2.91 (2.34–3.51) | 2.75 (2.42–3.30) | 3.05 (2.56–3.61) |
| 524,288 | 9.08 (8.82–9.43) | 7.72 (7.03–8.14) | 7.56 (7.23–7.94) | 7.83 (7.47–8.27) |
| 16,777,216 | 9.49 (9.30–9.78) | 8.09 (7.79–8.49) | 7.97 (7.51–8.44) | 8.11 (7.89–8.50) |
| instructions | 21.35 | 12.17 | 12.17 | 11.71 |
| bytes of code | 1140 | 398 | 391 | 355 |

## Heather

```heather
// Go through a text in JSON and count its values. `None` if a string has no end, or if the brackets don't match.
import std::word;
import native::native;
import native::forms;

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

// workaround: [[optimizer-chooses-what-is-a-routine]]. With all in one, the proof takes more steps than it may.
fn word_end::native → Native(word_end) { by read }

register native word_end::native;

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
L1:                                                 ·  test rsi,rsi
    0.05  cmp rcx,rdx                               ·  je L21
    0.05  jae L6                                    ·  xor r10d,r10d
L2:                                                 ·  xor r11d,r11d
    0.26  movzx eax,BYTE PTR [rdi+rcx*1]            ·  xor r9d,r9d
    0.26  cmp al,0x2c                               ·  xor eax,eax
    0.26  jae L3                                    ·  movabs r8,0x100002600
          mov esi,0x0                               ·  jmp L4
          cmp al,0x20                        L1:
          sete sil                               0.15  bt r8,rdx
          mov r8d,0x0                            0.15  jae L8
          cmp al,0xa                         L2:
          sete r8b                               0.27  add rax,0x1
          or esi,r8d                         L3:
          mov r8d,0x0                            0.37  cmp rax,rsi
          cmp al,0xd                             0.37  jae L10
          sete r8b                           L4:
          or esi,r8d                             0.39  movzx edx,BYTE PTR [rdi+rax*1]
          mov r8d,0x0                            0.39  cmp dl,0x20
          cmp al,0x9                             0.39  jbe L1
          sete r8b                               0.25  cmp dl,0x2c
          or esi,r8d                             0.25  je L2
          cmp sil,0x0                            0.18  cmp dl,0x3a
          jne L4                                 0.18  je L2
          add rcx,0x1                            0.14  cmp dl,0x22
          cmp rcx,rdx                            0.14  jne L19
          jb L2                                  0.06  lea rdx,[rax+0x1]
          jmp L6                                 0.06  cmp rdx,rsi
L3:                                              0.06  jb L7
    0.26  mov esi,0x0                                  jmp L17
    0.26  cmp al,0x2c                                  nop DWORD PTR [rax]
    0.26  sete sil                           L5:
    0.26  mov r8d,0x0                            0.37  mov rdx,rax
    0.26  cmp al,0x3a                        L6:
    0.26  sete r8b                               0.38  cmp rdx,rsi
    0.26  or esi,r8d                             0.38  jae L17
    0.26  mov r8d,0x0                        L7:
    0.26  cmp al,0x5d                            0.43  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.26  sete r8b                               0.43  lea rax,[rdx+0x1]
    0.26  or esi,r8d                             0.43  cmp cl,0x22
    0.26  mov r8d,0x0                            0.43  je L20
    0.26  cmp al,0x7d                            0.38  cmp cl,0x5c
    0.26  sete r8b                               0.38  jne L5
    0.26  or esi,r8d                                ·  cmp rax,rsi
    0.26  cmp sil,0x0                               ·  jae L17
    0.26  jne L5                                    ·  add rdx,0x2
    0.21  add rcx,0x1                               ·  jmp L6
    0.21  cmp rcx,rdx                                  nop DWORD PTR [rax+0x0]
    0.21  jb L2                              L8:
          jmp L6                                 0.07  cmp dl,0x5d
L4:                                              0.07  je L11
          mov rax,rcx                            0.06  cmp dl,0x7d
          jmp L7                                 0.06  jne L12
L5:                                              0.01  test r11b,0x1
    0.05  mov rax,rcx                            0.01  je L12
    0.05  jmp L7                             L9:
L6:                                              0.02  test r10d,r10d
          mov rax,rcx                            0.02  jle L12
L7:                                              0.02  add rax,0x1
    0.05  ret                                    0.02  shr r11,1
L8:                                              0.02  sub r10d,0x1
       ·  mov eax,0x0                            0.02  cmp rax,rsi
       ·  cmp rdx,rsi                            0.02  jb L4
       ·  setbe al                           L10:
       ·  ret                                       ·  test r10d,r10d
          int3                                      ·  mov rax,0xffffffffffffffff
          int3                                      ·  cmovne r9,rax
          int3                                      ·  mov rax,r9
          int3                                      ·  ret
          int3                                         nop DWORD PTR [rax+rax*1+0x0]
          int3                               L11:
          int3                                   0.01  test r11b,0x1
          int3                                   0.01  je L9
          int3                                         xchg ax,ax
          int3                               L12:
          int3                                   0.05  cmp rax,rsi
          int3                                   0.05  jae L17
          int3                                   0.05  mov rdx,rax
          int3                                   0.05  nop DWORD PTR [rax+rax*1+0x0]
          int3                               L13:
          int3                                   0.26  movzx ecx,BYTE PTR [rdi+rdx*1]
          int3                                   0.26  cmp cl,0x20
          int3                                   0.26  ja L15
          int3                                         bt r8,rcx
          int3                                         jae L16
          int3                               L14:
          int3                                   0.05  cmp rdx,rax
          int3                                   0.05  je L17
          int3                                   0.05  add r9,0x1
          int3                                   0.05  mov rax,rdx
          int3                                   0.05  jmp L3
          int3                               L15:
          int3                                   0.26  cmp cl,0x2c
          int3                                   0.26  je L14
          int3                                   0.22  cmp cl,0x3a
L9:                                              0.22  je L14
       ·  sub rsp,0x40                           0.22  and ecx,0xffffffdf
       ·  mov eax,0x0                            0.22  cmp cl,0x5d
       ·  mov ecx,0x0                            0.22  je L14
       ·  mov r8d,0x0                            0.21  nop WORD PTR [rax+rax*1+0x0]
       ·  mov r9d,0x0                        L16:
       ·  mov r10d,0x1                           0.21  add rdx,0x1
       ·  mov QWORD PTR [rsp],rdi                0.21  cmp rsi,rdx
       ·  mov QWORD PTR [rsp+0x8],rbx            0.21  jne L13
       ·  mov QWORD PTR [rsp+0x10],rbp                 jmp L14
       ·  mov QWORD PTR [rsp+0x18],r12                 nop DWORD PTR [rax+rax*1+0x0]
       ·  mov QWORD PTR [rsp+0x20],rsi       L17:
       ·  mov QWORD PTR [rsp+0x28],r13                 mov r9,0xffffffffffffffff
       ·  mov QWORD PTR [rsp+0x30],r14       L18:
       ·  mov QWORD PTR [rsp+0x38],r15                 mov rax,r9
       ·  mov rbx,rax                                  ret
       ·  mov rbp,rdx                                  nop DWORD PTR [rax+rax*1+0x0]
       ·  mov r12,r10                        L19:
       ·  mov r13,rax                            0.08  mov ecx,edx
       ·  mov r14,rax                            0.08  and ecx,0xffffffdf
       ·  mov r15,rax                            0.08  cmp cl,0x5b
       ·  cmp rbx,rbp                            0.08  jne L8
       ·  jae L27                                0.02  cmp r10d,0x3f
L10:                                             0.02  jg L12
    0.39  mov rax,QWORD PTR [rsp]                0.02  add r11,r11
    0.39  movzx eax,BYTE PTR [rax+rbx*1]         0.02  cmp dl,0x7b
    0.39  cmp al,0x2c                            0.02  sete dl
    0.39  jae L11                                0.02  add r10d,0x1
    0.20  mov ecx,0x0                            0.02  add r9,0x1
    0.20  cmp al,0x20                            0.02  movzx edx,dl
    0.20  sete cl                                0.02  or r11,rdx
    0.20  mov edx,0x0                            0.02  jmp L2
    0.20  cmp al,0xa                                   nop DWORD PTR [rax+rax*1+0x0]
    0.20  sete dl                            L20:
    0.20  or ecx,edx                             0.06  add r9,0x1
    0.20  mov edx,0x0                            0.06  jmp L3
    0.20  cmp al,0xd                         L21:
    0.20  sete dl                                      xor r9d,r9d
    0.20  or ecx,edx                                   jmp L18
    0.20  mov edx,0x0                                  xchg ax,ax
    0.20  cmp al,0x9
    0.20  sete dl
    0.20  or ecx,edx
    0.20  cmp cl,0x0
    0.20  je L12
    0.15  add rbx,0x1
    0.15  cmp rbx,rbp
    0.15  jb L10
          jmp L27
L11:
    0.19  mov ecx,0x0
    0.19  cmp al,0x2c
    0.19  sete cl
    0.19  mov edx,0x0
    0.19  cmp al,0x3a
    0.19  sete dl
    0.19  or ecx,edx
    0.19  cmp cl,0x0
    0.19  je L12
    0.11  add rbx,0x1
    0.11  cmp rbx,rbp
    0.11  jb L10
          jmp L27
L12:
    0.14  cmp al,0x22
    0.14  jne L21
    0.06  lea rcx,[rbx+0x1]
    0.06  mov rdx,QWORD PTR [rsp]
    0.06  cmp rcx,rbp
    0.06  jae L17
L13:
    0.43  movzx esi,BYTE PTR [rdx+rcx*1]
    0.43  cmp sil,al
    0.43  je L16
    0.38  cmp sil,0x5c
    0.38  jne L15
       ·  lea rsi,[rcx+0x1]
       ·  cmp rsi,rbp
       ·  jae L14
       ·  add rcx,0x2
       ·  cmp rcx,rbp
       ·  jb L13
          jmp L17
L14:
          mov rcx,rsi
          cmp rcx,rbp
          jb L13
          jmp L17
L15:
    0.37  add rcx,0x1
    0.37  cmp rcx,rbp
    0.37  jb L13
          jmp L17
L16:
    0.06  mov QWORD PTR [rsp],rdx
    0.06  mov rax,rcx
    0.06  jmp L18
L17:
          mov QWORD PTR [rsp],rdx
          mov rax,rcx
L18:
    0.06  cmp rbx,rax
    0.06  jae L20
    0.06  cmp rax,rbp
    0.06  jae L19
    0.06  lea rbx,[rax+0x1]
    0.06  add r15,0x1
    0.06  cmp rbx,rbp
    0.06  jb L10
          jmp L27
L19:
          mov r12d,0x0
          mov rbx,rbp
          cmp rbx,rbp
          jb L10
          jmp L27
L20:
          mov r12d,0x0
          mov rbx,rbp
          cmp rbx,rbp
          jb L10
          jmp L27
L21:
    0.08  mov ecx,0x0
    0.08  cmp al,0x5b
    0.08  sete cl
    0.08  mov edx,0x0
    0.08  cmp al,0x7b
    0.08  sete dl
    0.08  or ecx,edx
    0.08  mov edx,0x0
    0.08  cmp r13,0x40
    0.08  setb dl
    0.08  and ecx,edx
    0.08  cmp cl,0x0
    0.08  je L24
    0.02  cmp al,0x7b
    0.02  jne L22
    0.01  mov eax,0x1
    0.01  jmp L23
L22:
    0.01  mov eax,0x0
L23:
    0.02  add rbx,0x1
    0.02  add r15,0x1
    0.02  shl r14,1
    0.02  or r14,rax
    0.02  add r13,0x1
    0.02  cmp rbx,rbp
    0.02  jb L10
          jmp L27
L24:
    0.07  mov rcx,r14
    0.07  and rcx,0x1
    0.07  mov edx,0x0
    0.07  cmp al,0x5d
    0.07  sete dl
    0.07  mov esi,0x0
    0.07  cmp rcx,0x0
    0.07  sete sil
    0.07  and edx,esi
    0.07  mov esi,0x0
    0.07  cmp al,0x7d
    0.07  sete sil
    0.07  mov eax,0x0
    0.07  cmp rcx,0x1
    0.07  sete al
    0.07  and esi,eax
    0.07  or edx,esi
    0.07  mov eax,0x0
    0.07  cmp r13,0x0
    0.07  seta al
    0.07  and edx,eax
    0.07  cmp dl,0x0
    0.07  je L25
    0.02  add rbx,0x1
    0.02  shr r14,1
    0.02  sub r13,0x1
    0.02  cmp rbx,rbp
    0.02  jb L10
       ·  jmp L27
L25:
    0.05  mov rdi,QWORD PTR [rsp]
    0.05  mov rsi,QWORD PTR [rsp+0x20]
    0.05  mov rdx,rbp
    0.05  mov rcx,rbx
    0.05  call L1
    0.05  cmp rbx,rax
    0.05  jae L26
    0.05  add r15,0x1
    0.05  mov rbx,rax
    0.05  cmp rbx,rbp
    0.05  jb L10
          jmp L27
L26:
          mov r12d,0x0
          mov rbx,rbp
          cmp rbx,rbp
          jb L10
L27:
       ·  cmp r12b,0x0
       ·  je L29
       ·  cmp r13,0x0
       ·  jne L28
       ·  mov rbx,QWORD PTR [rsp+0x8]
       ·  mov rbp,QWORD PTR [rsp+0x10]
       ·  mov r12,QWORD PTR [rsp+0x18]
       ·  mov r13,QWORD PTR [rsp+0x28]
       ·  mov r14,QWORD PTR [rsp+0x30]
       ·  mov rdx,r15
       ·  mov r15,QWORD PTR [rsp+0x38]
       ·  jmp L31
L28:
          mov rbx,QWORD PTR [rsp+0x8]
          mov rbp,QWORD PTR [rsp+0x10]
          mov r12,QWORD PTR [rsp+0x18]
          mov r13,QWORD PTR [rsp+0x28]
          mov r14,QWORD PTR [rsp+0x30]
          mov r15,QWORD PTR [rsp+0x38]
          jmp L30
L29:
          mov rbx,QWORD PTR [rsp+0x8]
          mov rbp,QWORD PTR [rsp+0x10]
          mov r12,QWORD PTR [rsp+0x18]
          mov r13,QWORD PTR [rsp+0x28]
          mov r14,QWORD PTR [rsp+0x30]
          mov r15,QWORD PTR [rsp+0x38]
L30:
          mov eax,0x0
          add rsp,0x40
          ret
L31:
       ·  mov eax,0x1
       ·  add rsp,0x40
       ·  ret
a call starts here:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L9
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 21.35 for this machine code.
