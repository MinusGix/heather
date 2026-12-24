# add_big: a carry from one word to the next

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The carry comes from two jumps that nobody can predict, and gcc and Rust find it without one. This is the second form, with a buffer for the sum. The first gives back three words, and C can receive two.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 14.87 (15.88) | 3.68 (4.01) | 3.94 (4.01) | 2.21 (3.52) |
| 65,536 | 16.30 (17.14) | 3.89 (3.95) | 3.88 (3.92) | 2.29 (3.43) |
| 1,048,576 | 18.35 (22.39) | 4.89 (5.31) | 5.16 (15.76) | 3.71 (4.14) |
| instructions | 19.97 | 12.02 | 12.02 | 5.05 |
| bytes of code | 630 | 67 | 67 | 91 |

The compiler refuses `add_big`:

```
its result takes 3 words, and C can receive two
```

## Heather, `add_big_to` is measured

```heather
// Add a large number to another in its place. The carry out is the answer.
import std::word;
import std::data::list::buffer;

fn bit(b: Bool) → u64 { if b { 1 } else { 0 } }

fn add_big(xs, ys: List<u64>, n: u64, p: n.toNat() <= len(xs), q: n.toNat() <= len(ys)) → Pair<u64, List<u64>> {
    let mut a = Buffer::mk(xs, p);
    let mut carry = 0;
    for i in n {
        let s = a[i] + ys[i];
        let t = s + carry;
        carry := bit(s < ys[i]) | bit(t < s);
        a[i] := t;
    }
    (carry, a.items)
}

// The same with the sum in a third buffer, and its last word as the carry.
fn add_big_to(to, xs, ys: List<u64>, same_: len(xs) <= len(ys), room: len(xs) < len(to), small: len(to) < pow(2, 64)) → List<u64> {
    let mut out: Buffer(u64, Succ(len(xs))) = Buffer::mk(to, room);
    let mut carry = 0;
    let mut i: u64 = 0;
    while i.toNat() < len(xs) {
        let s = xs[i] + ys[i];
        let t = s + carry;
        carry := bit(s < ys[i]) | bit(t < s);
        out[i] := t;
        i := i + 1;
    }
    if i.toNat() <= len(xs) {
        out[i] := carry;
    }
    out.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t add_big(uint64_t *restrict xs, const uint64_t *restrict ys, size_t n) {
    uint64_t carry = 0;
    for (size_t i = 0; i < n; i++) {
        uint64_t s = xs[i] + ys[i], t = s + carry;
        carry = (s < ys[i]) | (t < s);
        xs[i] = t;
    }
    return carry;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  test rdx,rdx
       ·  sub rsp,0x10                              ·  je L2
       ·  mov rax,0x0                               ·  xor r8d,r8d
       ·  mov r9,0x0                                ·  xor eax,eax
L2:                                                 ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  cmp rax,rcx                        L1:
    1.00  jae L7                                 1.00  mov rcx,QWORD PTR [rsi+r8*8]
    1.00  mov r10,QWORD PTR [rdx+rax*8]          1.00  xor r9d,r9d
    1.00  mov r11,QWORD PTR [r8+rax*8]           1.00  add rcx,QWORD PTR [rdi+r8*8]
    1.00  add r10,r11                            1.00  setb r9b
    1.00  mov QWORD PTR [rsp+0x8],rsi            1.00  add rcx,rax
    1.00  mov rsi,r10                            1.00  setb al
    1.00  add rsi,r9                             1.00  mov QWORD PTR [rdi+r8*8],rcx
    1.00  cmp r10,r11                            1.00  add r8,0x1
    1.00  jae L3                                 1.00  movzx eax,al
    0.42  mov r9,0x1                             1.00  or rax,r9
    0.42  jmp L4                                 1.00  cmp rdx,r8
L3:                                              1.00  jne L1
    0.58  mov r9,0x0                                ·  ret
L4:                                                    nop DWORD PTR [rax+0x0]
    1.00  cmp rsi,r10                        L2:
    1.00  jae L5                                       xor eax,eax
    0.11  mov r10,0x1                                  ret
    0.11  jmp L6                                       cs nop WORD PTR [rax+rax*1+0x0]
L5:                                                    nop DWORD PTR [rax]
    0.89  mov r10,0x0
L6:
    1.00  or r9,r10
    1.00  mov QWORD PTR [rdi+rax*8],rsi
    1.00  add rax,0x1
    1.00  mov rsi,QWORD PTR [rsp+0x8]
    1.00  jmp L2
L7:
       ·  mov rdx,r9
       ·  mov r8,rsi
       ·  mov rsi,rdi
       ·  mov rdi,r8
       ·  cmp rax,rcx
       ·  ja L8
       ·  mov QWORD PTR [rsi+rax*8],rdx
       ·  mov rax,rsi
       ·  mov rdx,rdi
       ·  jmp L9
L8:
          mov rax,rsi
          mov rdx,rdi
L9:
       ·  add rsp,0x10
       ·  ret
L10:
       ·  mov rax,0x0
       ·  cmp rcx,r9
       ·  setbe al
       ·  mov r10,0x0
       ·  cmp rcx,rsi
       ·  setb r10b
       ·  and eax,r10d
       ·  ret
L11:
       ·  sub rsp,0x20
       ·  mov rax,0x8
       ·  mov r10,rsi
       ·  imul r10,rax
       ·  mov rax,0x8
       ·  mov r11,rcx
       ·  imul r11,rax
       ·  mov rax,0x0
       ·  cmp r10,0x0
       ·  sete al
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x0
       ·  cmp r11,0x0
       ·  sete r15b
       ·  or eax,r15d
       ·  mov r15,rdx
       ·  sub r15,rdi
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,rdi
       ·  sub r14,rdx
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov r13,0x0
       ·  cmp r10,r15
       ·  setbe r13b
       ·  mov r10,0x0
       ·  cmp r11,r14
       ·  setbe r10b
       ·  and r13d,r10d
       ·  or eax,r13d
       ·  mov QWORD PTR [rsp],r8
       ·  mov r10,rsi
       ·  mov r11,rdi
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp+0x8],r9
       ·  cmp al,0x0
       ·  je L12
       ·  mov rax,rdi
       ·  mov rdi,r11
       ·  mov r11,QWORD PTR [rsp]
       ·  mov QWORD PTR [rsp+0x10],r15
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  mov QWORD PTR [rsp],r15
       ·  mov r15,QWORD PTR [rsp+0x10]
       ·  jmp L13
L12:
          mov rsi,r10
          mov r8,QWORD PTR [rsp]
          mov r9,QWORD PTR [rsp+0x8]
          jmp L15
L13:
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,0x8
       ·  imul rsi,r15
       ·  mov r15,0x8
       ·  imul r9,r15
       ·  mov r15,0x0
       ·  cmp rsi,0x0
       ·  sete r15b
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,0x0
       ·  cmp r9,0x0
       ·  sete r14b
       ·  or r15d,r14d
       ·  mov r14,r8
       ·  sub r14,rdi
       ·  sub rdi,r8
       ·  mov r8,0x0
       ·  cmp rsi,r14
       ·  setbe r8b
       ·  mov rsi,0x0
       ·  cmp r9,rdi
       ·  setbe sil
       ·  and r8d,esi
       ·  or r15d,r8d
       ·  mov rsi,r15
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  cmp sil,0x0
       ·  jne L14
          mov rdi,rax
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov rax,rsi
          mov rsi,r10
          jmp L15
L14:
       ·  mov rsi,0x1
       ·  mov rdi,rax
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov rax,rsi
       ·  mov rsi,r10
L15:
       ·  add rsp,0x20
       ·  ret
a call starts here:
       ·  call L11
       ·  cmp eax,0x0
       ·  jne L16
          ud2
L16:
       ·  call L10
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `734a4f2cb4f25e2c` for this machine code.
