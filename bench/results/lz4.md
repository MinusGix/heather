# lz4: loops in a loop, lengths from the data, and copies that overlap

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

In the first cache gcc is 1.6 times as fast. We copy one byte at a time, and gcc calls `memcpy` for the bytes that come as they are. Larger data is 1.1 times gcc's, and as fast as Rust's. [Which functions are routines](../../docs/native/compiler-design.md#which-functions-are-routines) matters: now it's all one, and with four routines it took 5.8 cycles. The first form gives back the length too, and C can't receive that.

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 3.08 (2.58–3.35) | 1.77 (1.66–2.60) | 1.99 (1.82–2.57) | 3.58 (3.33–3.76) |
| 262,144 | 6.34 (5.71–6.44) | 6.36 (5.90–6.46) | 6.23 (6.02–6.41) | 7.44 (7.36–7.69) |
| 8,388,608 | 6.49 (6.44–6.60) | 6.42 (6.24–6.68) | 6.45 (6.39–6.48) | 7.75 (7.49–7.84) |
| instructions | 9.97 | 4.11 | 4.30 | 6.40 |
| bytes of code | 835 | 640 | 1306 | 600 |

The compiler refuses `lz4`:

```
its result takes 4 words, and C can receive two
```

## Heather, `lz4_into` is measured

```heather
// Decode a block of LZ4: a number of bytes as they are, then a copy of some that are already out, and so on.
import std::word;
import std::data::list::buffer;

struct Length {
    value: u64,
    after: u64,
}

// A length starts with 4 bits. If they are 15, bytes follow that are added, up to one that isn't 255.
fn length(xs: List<u8>, n, i, start: u64, fits: n.toNat() <= xs.len()) → Length {
    let mut value := start;
    let mut i := i;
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
fn put_plain(
    m: ℕ,
    out: &mut Buffer(u8, m),
    xs: List<u8>,
    o, j, count: u64,
    fits: o.toNat() + count.toNat() <= m,
    there: j.toNat() + count.toNat() <= xs.len(),
    small: m < 2 ^ 64,
) → Unit {
    for k in count {
        out[o + k] := xs[j + k];
    }
}

// Copy `count` bytes that are already out, from `back` places before `o`. The two may overlap: then a pattern is repeated.
fn put_again(
    m: ℕ,
    out: &mut Buffer(u8, m),
    o, back, count: u64,
    fits: o.toNat() + count.toNat() <= m,
    there: back <= o,
    some: 0 < back,
    small: m < 2 ^ 64,
) → Unit {
    for k in count {
        out[o + k] := out[o + k - back];
    }
}

// Where the next part starts, how many bytes are out, and whether all was well so far.
struct Next {
    i: u64,
    o: u64,
    good: Bool,
}

// workaround: [[loop-ends-through-three-ifs]]. This would be the body of the loop in `lz4`.
// One part: bytes as they are, and a copy, but for the last part, which has none.
fn part(
    m: ℕ,
    out: &mut Buffer(u8, m),
    xs: List<u8>,
    n, i, o, end: u64,
    fits: n.toNat() <= xs.len(),
    some: i < n,
    room: end.toNat() = m,
) → Next {
    let broken := Next { i: n, o: o, good: false };
    let token := xs[i];
    let plain := length(xs, n, i + 1, (token >> 4).resize(64), fits);
    let j := plain.after;
    if j <= n && plain.value <= n - j && o <= end && plain.value <= end - o {
        put_plain(m, &mut out, xs, o, j, plain.value, by omega, by omega, by omega);
        let o := o + plain.value;
        let i := j + plain.value;
        if i == n {
            Next { i: n, o: o, good: true }
        } else if 2 < n - i {
            let back := xs[i].resize(64) | xs[i + 1].resize(64) << 8;
            let same := length(xs, n, i + 2, (token & 15).resize(64), fits);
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

// The answer is how many bytes came out, or `None` if the block is broken or the room too small.
fn lz4(m: u64, out: &mut Buffer(u8, m.toNat()), xs: List<u8>, n: u64, fits: n.toNat() <= xs.len()) → Option<u64> {
    let mut i: u64 := 0;
    let mut o: u64 := 0;
    let mut good := true;
    while i < n {
        let next := part(m.toNat(), &mut out, xs, n, i, o, m, fits, by omega, Refl());
        o := next.o;
        good := good && next.good && i < next.i;
        // Each part moves on. This test says so.
        i := if i < next.i { next.i } else { n };
    }
    if good { Some(o) } else { None }
}

// C can't receive an answer besides a buffer, so this one gives back only the bytes.
fn lz4_into(to, xs: List<u8>, m, n: u64, room: m.toNat() <= to.len(), fits: n.toNat() <= xs.len()) → List<u8> {
    let mut out: Buffer(u8, m.toNat()) := Buffer::mk(to, room);
    let _ := lz4(m, &mut out, xs, n, fits);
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
          int3                                      ·  push r15
          int3                                      ·  push r14
          int3                                      ·  push r13
L1:                                                 ·  push r12
       ·  sub rsp,0x28                              ·  push rbp
       ·  mov eax,0x0                               ·  push rbx
       ·  mov ecx,0x0                               ·  sub rsp,0x18
       ·  mov QWORD PTR [rsp],rbp                   ·  mov QWORD PTR [rsp],rsi
       ·  mov QWORD PTR [rsp+0x8],r12               ·  test rcx,rcx
       ·  mov QWORD PTR [rsp+0x10],r13              ·  je L21
       ·  mov QWORD PTR [rsp+0x18],r14              ·  mov r14,rcx
       ·  mov QWORD PTR [rsp+0x20],r15              ·  mov r13,rdi
       ·  cmp rax,r9                                ·  mov r12,rdx
       ·  jae L25                                   ·  xor ecx,ecx
L2:                                                 ·  xor r9d,r9d
    0.04  movzx r10d,BYTE PTR [rdx+rax*1]           ·  nop DWORD PTR [rax+0x0]
    0.04  mov r11,r10                        L1:
    0.04  shr r11b,0x4                           0.04  movzx r15d,BYTE PTR [r12+rcx*1]
    0.04  movzx ebp,r11b                         0.04  lea rbp,[rcx+0x1]
    0.04  lea r11,[rax+0x1]                      0.04  mov ebx,r15d
    0.04  cmp rbp,0xf                            0.04  shr bl,0x4
    0.04  jne L5                                 0.04  cmp bl,0xf
    0.01  cmp r11,r9                             0.04  je L10
    0.01  jae L5                                 0.03  movzx ebx,bl
L3:                                          L2:
    0.01  movzx r12d,BYTE PTR [rdx+r11*1]        0.03  mov rax,r14
    0.01  cmp r12b,0xff                          0.03  sub rax,rbp
    0.01  jne L4                                 0.03  cmp rax,rbx
          add rbp,0xff                           0.03  jb L13
          add r11,0x1                        L3:
          cmp r11,r9                             0.04  mov rax,QWORD PTR [rsp]
          jb L3                                  0.04  sub rax,r9
          jmp L5                                 0.04  cmp rax,rbx
L4:                                              0.04  jb L13
    0.01  add rbp,r12                            0.04  test rbx,rbx
    0.01  add r11,0x1                            0.04  je L5
L5:                                          L4:
    0.04  cmp r11,r9                             0.03  lea rdi,[r13+r9*1+0x0]
    0.04  ja L22                                 0.03  lea rsi,[r12+rbp*1]
    0.04  mov r12,r9                             0.03  mov rdx,rbx
    0.04  sub r12,r11                            0.03  mov QWORD PTR [rsp+0x8],r9
    0.04  cmp rbp,r12                            0.03  call <_init+0x38>
    0.04  ja L21                                 0.03  mov r9,QWORD PTR [rsp+0x8]
    0.04  cmp rcx,r8                         L5:
    0.04  ja L20                                 0.04  lea rcx,[rbx+rbp*1]
    0.04  mov r12,r8                             0.04  lea rax,[rbx+r9*1]
    0.04  sub r12,rcx                            0.04  cmp rcx,r14
    0.04  cmp rbp,r12                            0.04  je L9
    0.04  ja L19                                 0.04  mov rdx,r14
    0.04  mov r12d,0x0                           0.04  sub rdx,rcx
    0.04  cmp r12,rbp                            0.04  cmp rdx,0x2
    0.04  jae L7                                 0.04  jbe L13
L6:                                              0.04  movzx r8d,BYTE PTR [r12+rcx*1+0x1]
    0.72  lea r13,[r11+r12*1]                    0.04  movzx edx,BYTE PTR [r12+rcx*1]
    0.72  movzx r13d,BYTE PTR [rdx+r13*1]        0.04  add rcx,0x2
    0.72  lea r14,[rcx+r12*1]                    0.04  shl r8d,0x8
    0.72  mov BYTE PTR [rdi+r14*1],r13b          0.04  or r8d,edx
    0.72  add r12,0x1                            0.04  mov edx,r15d
    0.72  cmp r12,rbp                            0.04  and edx,0xf
    0.72  jb L6                                  0.04  movsxd r8,r8d
L7:                                              0.04  cmp dl,0xf
    0.04  lea r12,[rcx+rbp*1]                    0.04  je L14
    0.04  add r11,rbp                            0.04  add edx,0x4
    0.04  cmp r11,r9                             0.04  movzx r9d,dl
    0.04  jne L8                                 0.04  lea rdx,[r8-0x1]
       ·  mov rcx,r9                             0.04  cmp rdx,rax
       ·  mov r10,rsi                            0.04  jae L13
       ·  mov rsi,r12                            0.04  mov rdx,QWORD PTR [rsp]
       ·  jmp L23                                0.04  sub rdx,rax
L8:                                              0.04  cmp rdx,r9
    0.04  mov rbp,r9                             0.04  jb L13
    0.04  sub rbp,r11                        L6:
    0.04  cmp rbp,0x2                            0.04  mov rdx,rax
    0.04  jbe L18                                0.04  lea rdi,[r13+rax*1+0x0]
    0.04  movzx ebp,BYTE PTR [rdx+r11*1]         0.04  sub rdx,r8
    0.04  lea r13,[r11+0x1]                      0.04  sub rdi,r8
    0.04  movzx r13d,BYTE PTR [rdx+r13*1]        0.04  add rdx,r13
    0.04  and r10d,0xf                           0.04  add rdi,r9
    0.04  movzx r10d,r10b                        0.04  nop DWORD PTR [rax+rax*1+0x0]
    0.04  add r11,0x2                        L7:
    0.04  cmp r10,0xf                            0.28  movzx esi,BYTE PTR [rdx]
    0.04  jne L11                                0.28  add rdx,0x1
          cmp r11,r9                             0.28  mov BYTE PTR [rdx+r8*1-0x1],sil
          jae L11                                0.28  cmp rdi,rdx
L9:                                              0.28  jne L7
          movzx r14d,BYTE PTR [rdx+r11*1]        0.04  add r9,rax
          cmp r14b,0xff                          0.04  cmp rcx,r14
          jne L10                                0.04  jb L1
          add r10,0xff                       L8:
          add r11,0x1                                  mov rax,r9
          cmp r11,r9                         L9:
          jb L9                                     ·  add rsp,0x18
          jmp L11                                   ·  pop rbx
L10:                                                ·  pop rbp
          add r10,r14                               ·  pop r12
          add r11,0x1                               ·  pop r13
L11:                                                ·  pop r14
    0.04  shl r13,0x8                               ·  pop r15
    0.04  or rbp,r13                                ·  ret
    0.04  cmp rbp,0x0                                  nop
    0.04  jne L12                            L10:
          mov r10,rsi                            0.01  mov ebx,0xf
          mov rsi,rcx                            0.01  cmp rbp,r14
          mov rcx,r9                             0.01  jb L12
          jmp L23                                      jmp L19
L12:                                                   nop
    0.04  cmp rbp,r12                        L11:
    0.04  ja L17                                       add rbp,0x1
    0.04  mov r13,r8                                   add rbx,0xff
    0.04  sub r13,r12                                  cmp rbp,r14
    0.04  cmp r10,r13                                  jae L2
    0.04  jae L16                            L12:
    0.04  sub r13,r10                            0.01  cmp BYTE PTR [r12+rbp*1],0xff
    0.04  cmp r13,0x3                            0.01  je L11
    0.04  jbe L15                                0.01  cmp rbp,r14
    0.04  lea rcx,[r10+0x4]                      0.01  jae L2
    0.04  mov r13d,0x0                           0.01  movzx eax,BYTE PTR [r12+rbp*1]
    0.04  cmp r13,rcx                            0.01  add rbp,0x1
    0.04  jae L14                                0.01  add rbx,rax
L13:                                             0.01  mov rax,r14
    0.28  lea r14,[r12+r13*1]                    0.01  sub rax,rbp
    0.28  mov r15,r14                            0.01  cmp rax,rbx
    0.28  sub r15,rbp                            0.01  jae L3
    0.28  movzx r15d,BYTE PTR [rdi+r15*1]    L13:
    0.28  mov BYTE PTR [rdi+r14*1],r15b                add rsp,0x18
    0.28  add r13,0x1                                  mov rax,0xffffffffffffffff
    0.28  cmp r13,rcx                                  pop rbx
    0.28  jb L13                                       pop rbp
L14:                                                   pop r12
    0.04  add r12,r10                                  pop r13
    0.04  add r12,0x4                                  pop r14
    0.04  mov rcx,r11                                  pop r15
    0.04  mov r10,rsi                                  ret
    0.04  mov rsi,r12                                  nop DWORD PTR [rax]
    0.04  jmp L23                            L14:
L15:                                                   mov edx,0xf
          mov r10,rsi                                  cmp rcx,r14
          mov rsi,rcx                                  jb L16
          mov rcx,r9                                   jmp L20
          jmp L23                                      nop WORD PTR [rax+rax*1+0x0]
L16:                                         L15:
          mov r10,rsi                                  add rcx,0x1
          mov rsi,rcx                                  add rdx,0xff
          mov rcx,r9                                   cmp rcx,r14
          jmp L23                                      jae L18
L17:                                         L16:
          mov r10,rsi                                  cmp BYTE PTR [r12+rcx*1],0xff
          mov rsi,rcx                                  je L15
          mov rcx,r9                                   cmp rcx,r14
          jmp L23                                      jae L18
L18:                                                   movzx esi,BYTE PTR [r12+rcx*1]
          mov r10,rsi                                  add rcx,0x1
          mov rsi,rcx                                  lea r9,[rdx+rsi*1+0x4]
          mov rcx,r9                         L17:
          jmp L23                                      lea rdx,[r8-0x1]
L19:                                                   cmp rdx,rax
          mov r10,rsi                                  jae L13
          mov rsi,rcx                                  mov rdx,QWORD PTR [rsp]
          mov rcx,r9                                   sub rdx,rax
          jmp L23                                      cmp rdx,r9
L20:                                                   jb L13
          mov r10,rsi                                  test r9,r9
          mov rsi,rcx                                  jne L6
          mov rcx,r9                                   add r9,rax
          jmp L23                                      cmp rcx,r14
L21:                                                   jb L1
          mov r10,rsi                                  jmp L8
          mov rsi,rcx                                  nop DWORD PTR [rax+0x0]
          mov rcx,r9                         L18:
          jmp L23                                      lea r9,[rdx+0x4]
L22:                                                   jmp L17
          mov r10,rsi                        L19:
          mov rsi,rcx                                  mov rax,r14
          mov rcx,r9                                   sub rax,rbp
L23:                                                   cmp rax,0xe
    0.04  cmp rax,rcx                                  jbe L13
    0.04  jae L24                                      mov rax,QWORD PTR [rsp]
    0.04  mov rax,rcx                                  sub rax,r9
    0.04  mov rcx,rsi                                  cmp rax,0xe
    0.04  mov rsi,r10                                  ja L4
    0.04  cmp rax,r9                                   jmp L13
    0.04  jb L2                                        nop DWORD PTR [rax+0x0]
       ·  jmp L25                            L20:
L24:                                                   lea rdx,[r8-0x1]
          mov rax,r9                                   cmp rdx,rax
          mov rcx,rsi                                  jae L13
          mov rsi,r10                                  mov rdx,QWORD PTR [rsp]
          cmp rax,r9                                   sub rdx,rax
          jb L2                                        cmp rdx,0x12
L25:                                                   jbe L13
       ·  mov rbp,QWORD PTR [rsp]                      mov r9d,0x13
       ·  mov r12,QWORD PTR [rsp+0x8]                  jmp L6
       ·  mov r13,QWORD PTR [rsp+0x10]       L21:
       ·  mov r14,QWORD PTR [rsp+0x18]                 xor eax,eax
       ·  mov r15,QWORD PTR [rsp+0x20]                 jmp L9
       ·  mov rax,rdi                            0.03  in .plt
       ·  mov rdx,rsi                            0.39  in __memcpy_avx512_unaligned_erms
       ·  add rsp,0x28
       ·  ret
L26:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp r9,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  ret
L27:
       ·  cmp rsi,0x0
       ·  je L29
       ·  cmp rcx,0x0
       ·  je L29
       ·  mov rax,rdx
       ·  sub rax,rdi
       ·  cmp rsi,rax
       ·  ja L28
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp rcx,rax
       ·  jbe L29
          mov eax,0x0
          jmp L30
L28:
          mov eax,0x0
          jmp L30
L29:
       ·  mov eax,0x1
L30:
       ·  ret
a call starts here:
       ·  call L27
       ·  cmp eax,0x0
       ·  jne L31
          ud2
L31:
       ·  call L26
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 9.97 for this machine code.
