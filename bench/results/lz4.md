# lz4: loops in a loop, lengths from the data, and copies that overlap

2026-12-24 20:02 UTC, commit fdc6c4a4b  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

In the first cache gcc is twice as fast. We copy one byte at a time, and gcc calls `memcpy` for the bytes that come as they are. Larger data is 1.1 times gcc's, and as fast as Rust's. [Which functions are routines](../../issues/optimizer-chooses-what-is-a-routine.md) matters: with four in place of one it takes 5.8 cycles. The first form gives back the length too, and C can't receive that.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 3.77 (3.13–4.05) | 1.79 (1.69–2.61) | 1.85 (1.80–2.59) | 3.53 (3.37–3.86) |
| 262,144 | 7.30 (7.16–7.47) | 6.42 (6.15–6.60) | 6.31 (6.16–6.42) | 7.50 (7.36–7.62) |
| 8,388,608 | 7.39 (7.19–7.46) | 6.40 (6.34–6.68) | 6.44 (6.31–6.57) | 7.76 (7.67–7.87) |
| instructions | 11.01 | 4.11 | 4.30 | 6.40 |
| bytes of code | 1148 | 640 | 1306 | 600 |

The compiler refuses `lz4`:

```
its result takes 4 words, and C can receive two
```

## Heather, `lz4_into` is measured

```heather
// Decode a block of LZ4: a number of bytes as they are, then a copy of some that are already out, and so on.
import std::word;
import std::data::list::buffer;
import native::native;
import native::forms;

struct Length {
    value: u64,
    after: u64
}

// A length starts with 4 bits. If they are 15, bytes follow that are added, up to one that isn't 255.
fn length(xs: List<u8>, n, i, start: u64, fits: n.toNat() <= len(xs)) → Length {
    let mut value = start;
    let mut i = i;
    if start == 15 {
        while i < n && xs[i] == 255 {
            value := value + 255;
            i := i + 1;
        }
        if i < n {
            value := value + xs[i].resize(64);
            i := i + 1;
        }
    }
    Length { value: value, after: i }
}

// Copy `count` bytes of `xs`, from place `j` on, to place `o`.
fn put_plain(m: Nat, out: &mut Buffer(u8, m), xs: List<u8>, o, j, count: u64, fits: o.toNat() + count.toNat() <= m, there: j.toNat() + count.toNat() <= len(xs), small: m < 2 ^ 64) → Unit {
    for k in count {
        out[o + k] := xs[j + k];
    }
}

// Copy `count` bytes that are already out, from `back` places before `o`. The two may overlap: then a pattern is repeated.
fn put_again(m: Nat, out: &mut Buffer(u8, m), o, back, count: u64, fits: o.toNat() + count.toNat() <= m, there: back <= o, some: 0 < back, small: m < 2 ^ 64) → Unit {
    for k in count {
        out[o + k] := out[o + k - back];
    }
}

// Where the next part starts, how many bytes are out, and whether all was well so far.
struct Next {
    i: u64,
    o: u64,
    good: Bool
}

// workaround: [[loop-ends-through-three-ifs]]. This would be the body of the loop in `lz4`.
// One part: bytes as they are, and a copy, but for the last part, which has none.
fn part(m: Nat, out: &mut Buffer(u8, m), xs: List<u8>, n, i, o, end: u64, fits: n.toNat() <= len(xs), some: i < n, room: end.toNat() == m) → Next {
    let broken = Next { i: n, o: o, good: false };
    let token = xs[i];
    let plain = length(xs, n, i + 1, (token >> 4).resize(64), fits);
    let j = plain.after;
    if j <= n && plain.value <= n - j && o <= end && plain.value <= end - o {
        put_plain(m, &mut out, xs, o, j, plain.value, by omega, by omega, by omega);
        let o = o + plain.value;
        let i = j + plain.value;
        if i == n {
            Next { i: n, o: o, good: true }
        } else if 2 < n - i {
            let back = xs[i].resize(64) | xs[i + 1].resize(64) << 8;
            let same = length(xs, n, i + 2, (token & 15).resize(64), fits);
            if 0 < back && back <= o && same.value < end - o && 4 <= end - o - same.value {
                put_again(m, &mut out, o, back, same.value + 4, by omega, by omega, by omega, by omega);
                Next { i: same.after, o: o + same.value + 4, good: true }
            } else {
                broken
            }
        } else {
            broken
        }
    } else {
        broken
    }
}

fn part::native → Native(part) { by read }

register native part::native;

// The answer is how many bytes came out, or `None` if the block is broken or the room too small.
fn lz4(m: u64, out: &mut Buffer(u8, m.toNat()), xs: List<u8>, n: u64, fits: n.toNat() <= len(xs)) → Option<u64> {
    let mut i: u64 = 0;
    let mut o: u64 = 0;
    let mut good = true;
    while i < n {
        let next = part(m.toNat(), &mut out, xs, n, i, o, m, fits, by omega, Refl());
        o := next.o;
        good := good && next.good && i < next.i;
        // Each part moves on. This test says so.
        i := if i < next.i { next.i } else { n };
    }
    if good { Some(o) } else { None }
}

// C can't receive an answer besides a buffer, so this one gives back only the bytes.
fn lz4_into(to, xs: List<u8>, m, n: u64, room: m.toNat() <= len(to), fits: n.toNat() <= len(xs)) → List<u8> {
    let mut out: Buffer(u8, m.toNat()) = Buffer::mk(to, room);
    let _ = lz4(m, &mut out, xs, n, fits);
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

/* A length starts with 4 bits. If they are 15, bytes follow that are added, up to one that isn't 255. */
static size_t length(const uint8_t *xs, size_t n, size_t *i, size_t start) {
    if (start == 15) {
        while (*i < n && xs[*i] == 255) { start += 255; ++*i; }
        if (*i < n) start += xs[(*i)++];
    }
    return start;
}

/* How many bytes came out, or -1 if the block is broken or the room too small. */
ptrdiff_t lz4(uint8_t *restrict to, size_t m, const uint8_t *restrict xs, size_t n) {
    size_t i = 0, o = 0;
    while (i < n) {
        uint8_t token = xs[i++];
        size_t plain = length(xs, n, &i, token >> 4);
        if (plain > n - i || plain > m - o) return -1;
        for (size_t k = 0; k < plain; k++) to[o + k] = xs[i + k];
        o += plain; i += plain;
        if (i == n) break;
        if (n - i <= 2) return -1;
        size_t back = xs[i] | xs[i + 1] << 8;
        i += 2;
        size_t same = length(xs, n, &i, token & 15) + 4;
        if (back == 0 || back > o || same > m - o) return -1;
        for (size_t k = 0; k < same; k++) to[o + k] = to[o + k - back];
        o += same;
    }
    return o;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  push r15
    0.04  sub rsp,0x10                              ·  push r14
    0.04  movzx eax,BYTE PTR [rdx+r9*1]             ·  push r13
    0.04  mov rcx,rax                               ·  push r12
    0.04  shr cl,0x4                                ·  push rbp
    0.04  movzx ecx,cl                              ·  push rbx
    0.04  add r9,0x1                                ·  sub rsp,0x18
    0.04  cmp rcx,0xf                               ·  mov QWORD PTR [rsp],rsi
    0.04  jne L5                                    ·  test rcx,rcx
    0.01  cmp r9,r8                                 ·  je L21
    0.01  jae L4                                    ·  mov r14,rcx
L2:                                                 ·  mov r13,rdi
    0.01  movzx r10d,BYTE PTR [rdx+r9*1]            ·  mov r12,rdx
    0.01  cmp r10b,0xff                             ·  xor ecx,ecx
    0.01  jne L3                                    ·  xor r9d,r9d
          add rcx,0xff                              ·  nop DWORD PTR [rax+0x0]
          add r9,0x1                         L1:
          cmp r9,r8                              0.04  movzx r15d,BYTE PTR [r12+rcx*1]
          jb L2                                  0.04  lea rbp,[rcx+0x1]
          jmp L4                                 0.04  mov ebx,r15d
L3:                                              0.04  shr bl,0x4
    0.01  add rcx,r10                            0.04  cmp bl,0xf
    0.01  add r9,0x1                             0.04  je L10
    0.01  mov r10,rcx                            0.03  movzx ebx,bl
    0.01  mov rcx,r9                         L2:
    0.01  mov r9,r10                             0.03  mov rax,r14
    0.01  jmp L6                                 0.03  sub rax,rbp
L4:                                              0.03  cmp rax,rbx
          mov r10,rcx                            0.03  jb L13
          mov rcx,r9                         L3:
          mov r9,r10                             0.04  mov rax,QWORD PTR [rsp]
          jmp L6                                 0.04  sub rax,r9
L5:                                              0.04  cmp rax,rbx
    0.03  mov r10,rcx                            0.04  jb L13
    0.03  mov rcx,r9                             0.04  test rbx,rbx
    0.03  mov r9,r10                             0.04  je L5
L6:                                          L4:
    0.04  cmp rcx,r8                             0.03  lea rdi,[r13+r9*1+0x0]
    0.04  ja L25                                 0.03  lea rsi,[r12+rbp*1]
    0.04  mov r10,r8                             0.03  mov rdx,rbx
    0.04  sub r10,rcx                            0.03  mov QWORD PTR [rsp+0x8],r9
    0.04  cmp r9,r10                             0.03  call <_init+0x38>
    0.04  ja L24                                 0.03  mov r9,QWORD PTR [rsp+0x8]
    0.04  mov r10,QWORD PTR [rsp+0x18]       L5:
    0.04  cmp r10,QWORD PTR [rsp+0x20]           0.04  lea rcx,[rbx+rbp*1]
    0.04  ja L23                                 0.04  lea rax,[rbx+r9*1]
    0.04  mov r11,QWORD PTR [rsp+0x20]           0.04  cmp rcx,r14
    0.04  sub r11,r10                            0.04  je L9
    0.04  cmp r9,r11                             0.04  mov rdx,r14
    0.04  ja L22                                 0.04  sub rdx,rcx
    0.04  mov r11d,0x0                           0.04  cmp rdx,0x2
    0.04  mov QWORD PTR [rsp],rax                0.04  jbe L13
    0.04  mov QWORD PTR [rsp+0x8],r15            0.04  movzx r8d,BYTE PTR [r12+rcx*1+0x1]
    0.04  cmp r11,r9                             0.04  movzx edx,BYTE PTR [r12+rcx*1]
    0.04  jae L8                                 0.04  add rcx,0x2
L7:                                              0.04  shl r8d,0x8
    0.72  lea rax,[rcx+r11*1]                    0.04  or r8d,edx
    0.72  movzx eax,BYTE PTR [rdx+rax*1]         0.04  mov edx,r15d
    0.72  lea r15,[r10+r11*1]                    0.04  and edx,0xf
    0.72  mov BYTE PTR [rdi+r15*1],al            0.04  movsxd r8,r8d
    0.72  add r11,0x1                            0.04  cmp dl,0xf
    0.72  cmp r11,r9                             0.04  je L14
    0.72  jb L7                                  0.04  add edx,0x4
L8:                                              0.04  movzx r9d,dl
    0.04  lea rax,[r10+r9*1]                     0.04  lea rdx,[r8-0x1]
    0.04  add rcx,r9                             0.04  cmp rdx,rax
    0.04  cmp rcx,r8                             0.04  jae L13
    0.04  jne L9                                 0.04  mov rdx,QWORD PTR [rsp]
       ·  mov ecx,0x1                            0.04  sub rdx,rax
       ·  mov r15,QWORD PTR [rsp+0x8]            0.04  cmp rdx,r9
       ·  mov rdx,rax                            0.04  jb L13
       ·  mov rax,r8                         L6:
       ·  mov r8,rsi                             0.04  mov rdx,rax
       ·  mov rsi,rdi                            0.04  lea rdi,[r13+rax*1+0x0]
       ·  mov rdi,r8                             0.04  sub rdx,r8
       ·  jmp L26                                0.04  sub rdi,r8
L9:                                              0.04  add rdx,r13
    0.04  mov r9,r8                              0.04  add rdi,r9
    0.04  sub r9,rcx                             0.04  nop DWORD PTR [rax+rax*1+0x0]
    0.04  cmp r9,0x2                         L7:
    0.04  jbe L21                                0.28  movzx esi,BYTE PTR [rdx]
    0.04  movzx r9d,BYTE PTR [rdx+rcx*1]         0.28  add rdx,0x1
    0.04  lea r11,[rcx+0x1]                      0.28  mov BYTE PTR [rdx+r8*1-0x1],sil
    0.04  movzx r11d,BYTE PTR [rdx+r11*1]        0.28  cmp rdi,rdx
    0.04  mov r15,QWORD PTR [rsp]                0.28  jne L7
    0.04  and r15d,0xf                           0.04  add r9,rax
    0.04  movzx r15d,r15b                        0.04  cmp rcx,r14
    0.04  add rcx,0x2                            0.04  jb L1
    0.04  cmp r15,0xf                        L8:
    0.04  jne L13                                      mov rax,r9
          mov QWORD PTR [rsp],rsi            L9:
          cmp rcx,r8                                ·  add rsp,0x18
          jae L12                                   ·  pop rbx
L10:                                                ·  pop rbp
          movzx esi,BYTE PTR [rdx+rcx*1]            ·  pop r12
          cmp sil,0xff                              ·  pop r13
          jne L11                                   ·  pop r14
          add r15,0xff                              ·  pop r15
          add rcx,0x1                               ·  ret
          cmp rcx,r8                                   nop
          jb L10                             L10:
          jmp L12                                0.01  mov ebx,0xf
L11:                                             0.01  cmp rbp,r14
          add r15,rsi                            0.01  jb L12
          lea rdx,[rcx+0x1]                            jmp L19
          mov rcx,r15                                  nop
          mov rsi,QWORD PTR [rsp]            L11:
          jmp L14                                      add rbp,0x1
L12:                                                   add rbx,0xff
          mov rsi,QWORD PTR [rsp]                      cmp rbp,r14
          mov rdx,rcx                                  jae L2
          mov rcx,r15                        L12:
          jmp L14                                0.01  cmp BYTE PTR [r12+rbp*1],0xff
L13:                                             0.01  je L11
    0.04  mov rdx,rcx                            0.01  cmp rbp,r14
    0.04  mov rcx,r15                            0.01  jae L2
L14:                                             0.01  movzx eax,BYTE PTR [r12+rbp*1]
    0.04  shl r11,0x8                            0.01  add rbp,0x1
    0.04  or r9,r11                              0.01  add rbx,rax
    0.04  cmp r9,0x0                             0.01  mov rax,r14
    0.04  jne L15                                0.01  sub rax,rbp
          mov ecx,0x0                            0.01  cmp rax,rbx
          mov r15,QWORD PTR [rsp+0x8]            0.01  jae L3
          mov rax,r8                         L13:
          mov rdx,r10                                  add rsp,0x18
          mov r8,rsi                                   mov rax,0xffffffffffffffff
          mov rsi,rdi                                  pop rbx
          mov rdi,r8                                   pop rbp
          jmp L26                                      pop r12
L15:                                                   pop r13
    0.04  cmp r9,rax                                   pop r14
    0.04  ja L20                                       pop r15
    0.04  mov r11,QWORD PTR [rsp+0x20]                 ret
    0.04  sub r11,rax                                  nop DWORD PTR [rax]
    0.04  cmp rcx,r11                        L14:
    0.04  jae L19                                      mov edx,0xf
    0.04  sub r11,rcx                                  cmp rcx,r14
    0.04  cmp r11,0x3                                  jb L16
    0.04  jbe L18                                      jmp L20
    0.04  lea r8,[rcx+0x4]                             nop WORD PTR [rax+rax*1+0x0]
    0.04  mov r10d,0x0                       L15:
    0.04  cmp r10,r8                                   add rcx,0x1
    0.04  jae L17                                      add rdx,0xff
L16:                                                   cmp rcx,r14
    0.28  lea r11,[rax+r10*1]                          jae L18
    0.28  mov r15,r11                        L16:
    0.28  sub r15,r9                                   cmp BYTE PTR [r12+rcx*1],0xff
    0.28  movzx r15d,BYTE PTR [rdi+r15*1]              je L15
    0.28  mov BYTE PTR [rdi+r11*1],r15b                cmp rcx,r14
    0.28  add r10,0x1                                  jae L18
    0.28  cmp r10,r8                                   movzx esi,BYTE PTR [r12+rcx*1]
    0.28  jb L16                                       add rcx,0x1
L17:                                                   lea r9,[rdx+rsi*1+0x4]
    0.04  add rax,rcx                        L17:
    0.04  add rax,0x4                                  lea rdx,[r8-0x1]
    0.04  mov ecx,0x1                                  cmp rdx,rax
    0.04  mov r15,QWORD PTR [rsp+0x8]                  jae L13
    0.04  mov r8,rax                                   mov rdx,QWORD PTR [rsp]
    0.04  mov rax,rdx                                  sub rdx,rax
    0.04  mov rdx,r8                                   cmp rdx,r9
    0.04  mov r8,rsi                                   jb L13
    0.04  mov rsi,rdi                                  test r9,r9
    0.04  mov rdi,r8                                   jne L6
    0.04  jmp L26                                      add r9,rax
L18:                                                   cmp rcx,r14
          mov ecx,0x0                                  jb L1
          mov r15,QWORD PTR [rsp+0x8]                  jmp L8
          mov rax,r8                                   nop DWORD PTR [rax+0x0]
          mov rdx,r10                        L18:
          mov r8,rsi                                   lea r9,[rdx+0x4]
          mov rsi,rdi                                  jmp L17
          mov rdi,r8                         L19:
          jmp L26                                      mov rax,r14
L19:                                                   sub rax,rbp
          mov ecx,0x0                                  cmp rax,0xe
          mov r15,QWORD PTR [rsp+0x8]                  jbe L13
          mov rax,r8                                   mov rax,QWORD PTR [rsp]
          mov rdx,r10                                  sub rax,r9
          mov r8,rsi                                   cmp rax,0xe
          mov rsi,rdi                                  ja L4
          mov rdi,r8                                   jmp L13
          jmp L26                                      nop DWORD PTR [rax+0x0]
L20:                                         L20:
          mov ecx,0x0                                  lea rdx,[r8-0x1]
          mov r15,QWORD PTR [rsp+0x8]                  cmp rdx,rax
          mov rax,r8                                   jae L13
          mov rdx,r10                                  mov rdx,QWORD PTR [rsp]
          mov r8,rsi                                   sub rdx,rax
          mov rsi,rdi                                  cmp rdx,0x12
          mov rdi,r8                                   jbe L13
          jmp L26                                      mov r9d,0x13
L21:                                                   jmp L6
          mov ecx,0x0                        L21:
          mov r15,QWORD PTR [rsp+0x8]                  xor eax,eax
          mov rax,r8                                   jmp L9
          mov rdx,r10                            0.03  in .plt
          mov r8,rsi                             0.39  in __memcpy_avx512_unaligned_erms
          mov rsi,rdi
          mov rdi,r8
          jmp L26
L22:
          mov ecx,0x0
          mov rax,r8
          mov rdx,r10
          mov r8,rsi
          mov rsi,rdi
          mov rdi,r8
          jmp L26
L23:
          mov ecx,0x0
          mov rax,r8
          mov rdx,r10
          mov r8,rsi
          mov rsi,rdi
          mov rdi,r8
          jmp L26
L24:
          mov ecx,0x0
          mov rax,r8
          mov rdx,QWORD PTR [rsp+0x18]
          mov r8,rsi
          mov rsi,rdi
          mov rdi,r8
          jmp L26
L25:
          mov ecx,0x0
          mov rax,r8
          mov rdx,QWORD PTR [rsp+0x18]
          mov r8,rsi
          mov rsi,rdi
          mov rdi,r8
L26:
    0.04  add rsp,0x10
    0.04  ret
L27:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp r9,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
L28:
       ·  sub rsp,0x38
       ·  mov eax,0x0
       ·  mov r10d,0x0
       ·  mov QWORD PTR [rsp+0x10],rbp
       ·  mov QWORD PTR [rsp+0x18],r12
       ·  mov QWORD PTR [rsp+0x20],r13
       ·  mov QWORD PTR [rsp+0x28],r14
       ·  mov QWORD PTR [rsp+0x30],r15
       ·  mov rbp,rax
       ·  mov r12,r9
       ·  mov r13,rdx
       ·  mov r14,rcx
       ·  mov r15,r8
       ·  cmp rbp,r12
       ·  jae L31
L29:
    0.04  mov QWORD PTR [rsp],rax
    0.04  mov QWORD PTR [rsp+0x8],r15
    0.04  mov rdx,r13
    0.04  mov rcx,r14
    0.04  mov r8,r12
    0.04  mov r9,rbp
    0.04  call L1
    0.04  mov rcx,rdx
    0.04  mov rdx,rdi
    0.04  mov rdi,rsi
    0.04  mov rsi,rdx
    0.04  cmp rbp,rax
    0.04  jae L30
    0.04  mov rbp,rax
    0.04  mov rax,rcx
    0.04  cmp rbp,r12
    0.04  jb L29
       ·  jmp L31
L30:
          mov rbp,r12
          mov rax,rcx
          cmp rbp,r12
          jb L29
L31:
       ·  mov rbp,QWORD PTR [rsp+0x10]
       ·  mov r12,QWORD PTR [rsp+0x18]
       ·  mov r13,QWORD PTR [rsp+0x20]
       ·  mov r14,QWORD PTR [rsp+0x28]
       ·  mov r15,QWORD PTR [rsp+0x30]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x38
       ·  ret
L32:
       ·  cmp rsi,0x0
       ·  je L34
       ·  cmp rcx,0x0
       ·  je L34
       ·  mov rax,rdx
       ·  sub rax,rdi
       ·  cmp rsi,rax
       ·  ja L33
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  jbe L34
          mov eax,0x0
          jmp L35
L33:
          mov eax,0x0
          jmp L35
L34:
       ·  mov eax,0x1
L35:
       ·  ret
a call starts here:
       ·  call L32
       ·  cmp eax,0x0
       ·  jne L36
          ud2
L36:
       ·  call L27
       ·  cmp eax,0x0
       ·  jne L28
          ud2
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 11.01 for this machine code.
