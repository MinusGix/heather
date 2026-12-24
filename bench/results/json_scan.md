# json_scan: branches that depend on each byte, with small loops behind them

2026-12-24 20:32 UTC, commit 72f2826f6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Eight comparisons for each byte of a number or word, to find where it ends. gcc asks first whether the byte is above 32, and nearly all are. [By hand](../../issues/optimizer-tests-on-one-word-as-a-tree.md) that takes 5.0 cycles in place of 6.5. **This was written for older machine code, with 21.85 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|
| 16,384 | 2.89 (2.43–3.50) | 2.78 (2.41–3.32) | 2.99 (2.55–3.63) |
| 524,288 | 7.68 (7.42–8.17) | 7.52 (7.22–8.00) | 7.82 (7.57–8.27) |
| 16,777,216 | 8.08 (7.76–8.46) | 7.90 (7.60–8.46) | 8.28 (7.91–8.59) |
| instructions | 12.17 | 12.17 | 11.71 |
| bytes of code | 398 | 391 | 355 |

The compiler refuses `json_scan`:

```
the kernel has to run the compiler for the proof, and this one takes more than the 100 million steps that one proof may take.
```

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
gcc -O2
       ·  test rsi,rsi
       ·  je L21
       ·  xor r10d,r10d
       ·  xor r11d,r11d
       ·  xor r9d,r9d
       ·  xor eax,eax
       ·  movabs r8,0x100002600
       ·  jmp L4
L1:
    0.15  bt r8,rdx
    0.15  jae L8
L2:
    0.27  add rax,0x1
L3:
    0.37  cmp rax,rsi
    0.37  jae L10
L4:
    0.39  movzx edx,BYTE PTR [rdi+rax*1]
    0.39  cmp dl,0x20
    0.39  jbe L1
    0.25  cmp dl,0x2c
    0.25  je L2
    0.18  cmp dl,0x3a
    0.18  je L2
    0.14  cmp dl,0x22
    0.14  jne L19
    0.06  lea rdx,[rax+0x1]
    0.06  cmp rdx,rsi
    0.06  jb L7
          jmp L17
          nop DWORD PTR [rax]
L5:
    0.37  mov rdx,rax
L6:
    0.38  cmp rdx,rsi
    0.38  jae L17
L7:
    0.43  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.43  lea rax,[rdx+0x1]
    0.43  cmp cl,0x22
    0.43  je L20
    0.38  cmp cl,0x5c
    0.38  jne L5
       ·  cmp rax,rsi
       ·  jae L17
       ·  add rdx,0x2
       ·  jmp L6
          nop DWORD PTR [rax+0x0]
L8:
    0.07  cmp dl,0x5d
    0.07  je L11
    0.06  cmp dl,0x7d
    0.06  jne L12
    0.01  test r11b,0x1
    0.01  je L12
L9:
    0.02  test r10d,r10d
    0.02  jle L12
    0.02  add rax,0x1
    0.02  shr r11,1
    0.02  sub r10d,0x1
    0.02  cmp rax,rsi
    0.02  jb L4
L10:
       ·  test r10d,r10d
       ·  mov rax,0xffffffffffffffff
       ·  cmovne r9,rax
       ·  mov rax,r9
       ·  ret
          nop DWORD PTR [rax+rax*1+0x0]
L11:
    0.01  test r11b,0x1
    0.01  je L9
          xchg ax,ax
L12:
    0.05  cmp rax,rsi
    0.05  jae L17
    0.05  mov rdx,rax
    0.05  nop DWORD PTR [rax+rax*1+0x0]
L13:
    0.26  movzx ecx,BYTE PTR [rdi+rdx*1]
    0.26  cmp cl,0x20
    0.26  ja L15
          bt r8,rcx
          jae L16
L14:
    0.05  cmp rdx,rax
    0.05  je L17
    0.05  add r9,0x1
    0.05  mov rax,rdx
    0.05  jmp L3
L15:
    0.26  cmp cl,0x2c
    0.26  je L14
    0.22  cmp cl,0x3a
    0.22  je L14
    0.22  and ecx,0xffffffdf
    0.22  cmp cl,0x5d
    0.22  je L14
    0.21  nop WORD PTR [rax+rax*1+0x0]
L16:
    0.21  add rdx,0x1
    0.21  cmp rsi,rdx
    0.21  jne L13
          jmp L14
          nop DWORD PTR [rax+rax*1+0x0]
L17:
          mov r9,0xffffffffffffffff
L18:
          mov rax,r9
          ret
          nop DWORD PTR [rax+rax*1+0x0]
L19:
    0.08  mov ecx,edx
    0.08  and ecx,0xffffffdf
    0.08  cmp cl,0x5b
    0.08  jne L8
    0.02  cmp r10d,0x3f
    0.02  jg L12
    0.02  add r11,r11
    0.02  cmp dl,0x7b
    0.02  sete dl
    0.02  add r10d,0x1
    0.02  add r9,0x1
    0.02  movzx edx,dl
    0.02  or r11,rdx
    0.02  jmp L2
          nop DWORD PTR [rax+rax*1+0x0]
L20:
    0.06  add r9,0x1
    0.06  jmp L3
L21:
          xor r9d,r9d
          jmp L18
          xchg ax,ax
```
