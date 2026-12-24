# json_scan: branches that depend on each byte, with small loops behind them

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Eight comparisons for each byte of a number or word, to find where it ends. gcc asks first whether the byte is above 32, and nearly all are. [By hand](../../issues/optimizer-tests-on-one-word-as-a-tree.md) that takes 5.0 cycles in place of 6.5.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 6.42 (5.74–6.95) | 2.91 (2.42–3.53) | 2.79 (2.41–3.22) | 3.04 (2.55–3.66) |
| 524,288 | 10.11 (9.96–10.56) | 7.75 (7.35–8.15) | 7.54 (7.21–7.75) | 7.83 (7.27–8.27) |
| 16,777,216 | 10.53 (10.24–10.85) | 8.07 (7.76–8.55) | 7.85 (7.52–8.40) | 8.22 (7.89–8.58) |
| instructions | 21.85 | 12.17 | 12.17 | 11.71 |
| bytes of code | 1107 | 398 | 391 | 355 |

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
    0.05  jae L4                                    ·  xor r10d,r10d
L2:                                                 ·  xor r11d,r11d
    0.26  movzx eax,BYTE PTR [rdi+rcx*1]            ·  xor r9d,r9d
    0.26  mov esi,0x0                               ·  xor eax,eax
    0.26  cmp al,0x20                               ·  movabs r8,0x100002600
    0.26  sete sil                                  ·  jmp L4
    0.26  mov r8d,0x0                        L1:
    0.26  cmp al,0xa                             0.15  bt r8,rdx
    0.26  sete r8b                               0.15  jae L8
    0.26  or esi,r8d                         L2:
    0.26  mov r8d,0x0                            0.27  add rax,0x1
    0.26  cmp al,0xd                         L3:
    0.26  sete r8b                               0.37  cmp rax,rsi
    0.26  or esi,r8d                             0.37  jae L10
    0.26  mov r8d,0x0                        L4:
    0.26  cmp al,0x9                             0.39  movzx edx,BYTE PTR [rdi+rax*1]
    0.26  sete r8b                               0.39  cmp dl,0x20
    0.26  or esi,r8d                             0.39  jbe L1
    0.26  mov r8d,0x0                            0.25  cmp dl,0x2c
    0.26  cmp al,0x2c                            0.25  je L2
    0.26  sete r8b                               0.18  cmp dl,0x3a
    0.26  or esi,r8d                             0.18  je L2
    0.26  mov r8d,0x0                            0.14  cmp dl,0x22
    0.26  cmp al,0x3a                            0.14  jne L19
    0.26  sete r8b                               0.06  lea rdx,[rax+0x1]
    0.26  or esi,r8d                             0.06  cmp rdx,rsi
    0.26  mov r8d,0x0                            0.06  jb L7
    0.26  cmp al,0x5d                                  jmp L17
    0.26  sete r8b                                     nop DWORD PTR [rax]
    0.26  or esi,r8d                         L5:
    0.26  mov r8d,0x0                            0.37  mov rdx,rax
    0.26  cmp al,0x7d                        L6:
    0.26  sete r8b                               0.38  cmp rdx,rsi
    0.26  or esi,r8d                             0.38  jae L17
    0.26  cmp sil,0x0                        L7:
    0.26  jne L3                                 0.43  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.21  add rcx,0x1                            0.43  lea rax,[rdx+0x1]
    0.21  cmp rcx,rdx                            0.43  cmp cl,0x22
    0.21  jb L2                                  0.43  je L20
          jmp L4                                 0.38  cmp cl,0x5c
L3:                                              0.38  jne L5
    0.05  mov rax,rcx                               ·  cmp rax,rsi
    0.05  jmp L5                                    ·  jae L17
L4:                                                 ·  add rdx,0x2
          mov rax,rcx                               ·  jmp L6
L5:                                                    nop DWORD PTR [rax+0x0]
    0.05  ret                                L8:
L6:                                              0.07  cmp dl,0x5d
       ·  mov eax,0x0                            0.07  je L11
       ·  cmp rdx,rsi                            0.06  cmp dl,0x7d
       ·  setbe al                               0.06  jne L12
       ·  ret                                    0.01  test r11b,0x1
L7:                                              0.01  je L12
       ·  sub rsp,0x40                       L9:
       ·  mov eax,0x0                            0.02  test r10d,r10d
       ·  mov ecx,0x0                            0.02  jle L12
       ·  mov r8d,0x0                            0.02  add rax,0x1
       ·  mov r9d,0x0                            0.02  shr r11,1
       ·  mov r10d,0x1                           0.02  sub r10d,0x1
       ·  mov QWORD PTR [rsp],rbx                0.02  cmp rax,rsi
       ·  mov QWORD PTR [rsp+0x8],rbp            0.02  jb L4
       ·  mov QWORD PTR [rsp+0x10],r12       L10:
       ·  mov QWORD PTR [rsp+0x18],r13              ·  test r10d,r10d
       ·  mov QWORD PTR [rsp+0x20],r14              ·  mov rax,0xffffffffffffffff
       ·  mov QWORD PTR [rsp+0x28],r15              ·  cmovne r9,rax
       ·  mov rbx,rax                               ·  mov rax,r9
       ·  mov rbp,rdx                               ·  ret
       ·  mov r12,rdi                                  nop DWORD PTR [rax+rax*1+0x0]
       ·  mov r13,r10                        L11:
       ·  mov r14,rax                            0.01  test r11b,0x1
       ·  mov r15,rax                            0.01  je L9
       ·  cmp rbx,rbp                                  xchg ax,ax
       ·  jae L29                            L12:
L8:                                              0.05  cmp rax,rsi
    0.39  movzx ecx,BYTE PTR [r12+rbx*1]         0.05  jae L17
    0.39  cmp cl,0x20                            0.05  mov rdx,rax
    0.39  jne L9                                 0.05  nop DWORD PTR [rax+rax*1+0x0]
    0.15  add rbx,0x1                        L13:
    0.15  cmp rbx,rbp                            0.26  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.15  jb L8                                  0.26  cmp cl,0x20
          jmp L29                                0.26  ja L15
L9:                                                    bt r8,rcx
    0.25  cmp cl,0xa                                   jae L16
    0.25  jne L10                            L14:
          add rbx,0x1                            0.05  cmp rdx,rax
          cmp rbx,rbp                            0.05  je L17
          jb L8                                  0.05  add r9,0x1
          jmp L29                                0.05  mov rax,rdx
L10:                                             0.05  jmp L3
    0.25  cmp cl,0xd                         L15:
    0.25  jne L11                                0.26  cmp cl,0x2c
          add rbx,0x1                            0.26  je L14
          cmp rbx,rbp                            0.22  cmp cl,0x3a
          jb L8                                  0.22  je L14
          jmp L29                                0.22  and ecx,0xffffffdf
L11:                                             0.22  cmp cl,0x5d
    0.25  cmp cl,0x9                             0.22  je L14
    0.25  jne L12                                0.21  nop WORD PTR [rax+rax*1+0x0]
          add rbx,0x1                        L16:
          cmp rbx,rbp                            0.21  add rdx,0x1
          jb L8                                  0.21  cmp rsi,rdx
          jmp L29                                0.21  jne L13
L12:                                                   jmp L14
    0.25  cmp cl,0x2c                                  nop DWORD PTR [rax+rax*1+0x0]
    0.25  jne L13                            L17:
    0.07  add rbx,0x1                                  mov r9,0xffffffffffffffff
    0.07  cmp rbx,rbp                        L18:
    0.07  jb L8                                        mov rax,r9
          jmp L29                                      ret
L13:                                                   nop DWORD PTR [rax+rax*1+0x0]
    0.18  cmp cl,0x3a                        L19:
    0.18  jne L14                                0.08  mov ecx,edx
    0.04  add rbx,0x1                            0.08  and ecx,0xffffffdf
    0.04  cmp rbx,rbp                            0.08  cmp cl,0x5b
    0.04  jb L8                                  0.08  jne L8
          jmp L29                                0.02  cmp r10d,0x3f
L14:                                             0.02  jg L12
    0.14  cmp cl,0x22                            0.02  add r11,r11
    0.14  jne L23                                0.02  cmp dl,0x7b
    0.06  lea rdx,[rbx+0x1]                      0.02  sete dl
    0.06  cmp rdx,rbp                            0.02  add r10d,0x1
    0.06  jae L19                                0.02  add r9,0x1
L15:                                             0.02  movzx edx,dl
    0.43  movzx edi,BYTE PTR [r12+rdx*1]         0.02  or r11,rdx
    0.43  cmp dil,cl                             0.02  jmp L2
    0.43  je L18                                       nop DWORD PTR [rax+rax*1+0x0]
    0.38  cmp dil,0x5c                       L20:
    0.38  jne L17                                0.06  add r9,0x1
       ·  lea rdi,[rdx+0x1]                      0.06  jmp L3
       ·  cmp rdi,rbp                        L21:
       ·  jae L16                                      xor r9d,r9d
       ·  add rdx,0x2                                  jmp L18
       ·  cmp rdx,rbp                                  xchg ax,ax
       ·  jb L15
          jmp L19
L16:
          mov rdx,rdi
          cmp rdx,rbp
          jb L15
          jmp L19
L17:
    0.37  add rdx,0x1
    0.37  cmp rdx,rbp
    0.37  jb L15
          jmp L19
L18:
    0.06  mov rcx,rdx
    0.06  jmp L20
L19:
          mov rcx,rdx
L20:
    0.06  cmp rbx,rcx
    0.06  jae L22
    0.06  cmp rcx,rbp
    0.06  jae L21
    0.06  lea rbx,[rcx+0x1]
    0.06  add rax,0x1
    0.06  cmp rbx,rbp
    0.06  jb L8
          jmp L29
L21:
          mov r13d,0x0
          mov rbx,rbp
          cmp rbx,rbp
          jb L8
          jmp L29
L22:
          mov r13d,0x0
          mov rbx,rbp
          cmp rbx,rbp
          jb L8
          jmp L29
L23:
    0.08  mov edx,0x0
    0.08  cmp cl,0x5b
    0.08  sete dl
    0.08  mov edi,0x0
    0.08  cmp cl,0x7b
    0.08  sete dil
    0.08  or edx,edi
    0.08  mov edi,0x0
    0.08  cmp r14,0x40
    0.08  setb dil
    0.08  and edx,edi
    0.08  cmp dl,0x0
    0.08  je L26
    0.02  cmp cl,0x7b
    0.02  jne L24
    0.01  mov ecx,0x1
    0.01  jmp L25
L24:
    0.01  mov ecx,0x0
L25:
    0.02  add rbx,0x1
    0.02  add rax,0x1
    0.02  shl r15,1
    0.02  or r15,rcx
    0.02  add r14,0x1
    0.02  cmp rbx,rbp
    0.02  jb L8
          jmp L29
L26:
    0.07  mov rdx,r15
    0.07  and rdx,0x1
    0.07  mov edi,0x0
    0.07  cmp cl,0x5d
    0.07  sete dil
    0.07  mov r8d,0x0
    0.07  cmp rdx,0x0
    0.07  sete r8b
    0.07  and edi,r8d
    0.07  mov r8d,0x0
    0.07  cmp cl,0x7d
    0.07  sete r8b
    0.07  mov ecx,0x0
    0.07  cmp rdx,0x1
    0.07  sete cl
    0.07  and r8d,ecx
    0.07  or edi,r8d
    0.07  mov ecx,0x0
    0.07  cmp r14,0x0
    0.07  seta cl
    0.07  and edi,ecx
    0.07  cmp dil,0x0
    0.07  je L27
    0.02  add rbx,0x1
    0.02  shr r15,1
    0.02  sub r14,0x1
    0.02  cmp rbx,rbp
    0.02  jb L8
       ·  jmp L29
L27:
    0.05  mov QWORD PTR [rsp+0x30],rax
    0.05  mov QWORD PTR [rsp+0x38],rsi
    0.05  mov rdi,r12
    0.05  mov rdx,rbp
    0.05  mov rcx,rbx
    0.05  call L1
    0.05  mov rcx,rax
    0.05  mov rax,QWORD PTR [rsp+0x30]
    0.05  mov rsi,QWORD PTR [rsp+0x38]
    0.05  cmp rbx,rcx
    0.05  jae L28
    0.05  add rax,0x1
    0.05  mov rbx,rcx
    0.05  cmp rbx,rbp
    0.05  jb L8
          jmp L29
L28:
          mov r13d,0x0
          mov rbx,rbp
          cmp rbx,rbp
          jb L8
L29:
       ·  cmp r13b,0x0
       ·  je L31
       ·  cmp r14,0x0
       ·  jne L30
       ·  mov rbx,QWORD PTR [rsp]
       ·  mov rbp,QWORD PTR [rsp+0x8]
       ·  mov r12,QWORD PTR [rsp+0x10]
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x20]
       ·  mov r15,QWORD PTR [rsp+0x28]
       ·  mov rdx,rax
       ·  jmp L33
L30:
          mov rbx,QWORD PTR [rsp]
          mov rbp,QWORD PTR [rsp+0x8]
          mov r12,QWORD PTR [rsp+0x10]
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x20]
          mov r15,QWORD PTR [rsp+0x28]
          jmp L32
L31:
          mov rbx,QWORD PTR [rsp]
          mov rbp,QWORD PTR [rsp+0x8]
          mov r12,QWORD PTR [rsp+0x10]
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x20]
          mov r15,QWORD PTR [rsp+0x28]
L32:
          mov eax,0x0
          add rsp,0x40
          ret
L33:
       ·  mov eax,0x1
       ·  add rsp,0x40
       ·  ret
a call starts here:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L7
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 21.85 for this machine code.
