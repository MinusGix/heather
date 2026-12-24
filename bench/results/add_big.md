# add_big: a carry from one word to the next

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, and the carry comes without a jump. gcc has four instructions fewer, and that costs nothing here, since each word waits for the carry of the last. This is the second form, with a buffer for the sum. The first gives back three words, and C can receive two.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 4.00 (4.02) | 3.98 (4.01) | 3.79 (4.00) | 3.43 (3.52) |
| 65,536 | 3.87 (4.09) | 3.87 (3.92) | 3.91 (3.92) | 3.43 (3.43) |
| 1,048,576 | 4.18 (4.63) | 4.07 (4.13) | 3.92 (4.35) | 3.54 (3.66) |
| instructions | 16.34 | 12.02 | 12.02 | 5.05 |
| bytes of code | 491 | 67 | 67 | 91 |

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
Heather                                    gcc -O2
L1:                                               ·  test rdx,rdx
       ·  sub rsp,0x8                             ·  je L2
       ·  mov eax,0x0                             ·  xor r8d,r8d
       ·  mov r9d,0x0                             ·  xor eax,eax
       ·  mov QWORD PTR [rsp],r15                 ·  nop WORD PTR [rax+rax*1+0x0]
       ·  cmp rax,rcx                      L1:
       ·  jae L3                               1.00  mov rcx,QWORD PTR [rsi+r8*8]
L2:                                            1.00  xor r9d,r9d
    1.00  mov r10,QWORD PTR [rdx+rax*8]        1.00  add rcx,QWORD PTR [rdi+r8*8]
    1.00  mov r11,QWORD PTR [r8+rax*8]         1.00  setb r9b
    1.00  add r10,r11                          1.00  add rcx,rax
    1.00  mov r15,r10                          1.00  setb al
    1.00  add r15,r9                           1.00  mov QWORD PTR [rdi+r8*8],rcx
    1.00  mov QWORD PTR [rdi+rax*8],r15        1.00  add r8,0x1
    1.00  mov r9d,0x0                          1.00  movzx eax,al
    1.00  cmp r10,r11                          1.00  or rax,r9
    1.00  setb r9b                             1.00  cmp rdx,r8
    1.00  mov r11d,0x0                         1.00  jne L1
    1.00  cmp r15,r10                             ·  ret
    1.00  setb r11b                                  nop DWORD PTR [rax+0x0]
    1.00  or r9,r11                        L2:
    1.00  add rax,0x1                                xor eax,eax
    1.00  cmp rax,rcx                                ret
    1.00  jb L2                                      cs nop WORD PTR [rax+rax*1+0x0]
L3:                                                  nop DWORD PTR [rax]
       ·  cmp rax,rcx
       ·  ja L4
       ·  mov QWORD PTR [rdi+rax*8],r9
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  jmp L5
L4:
          mov r15,QWORD PTR [rsp]
          mov rax,rdi
          mov rdx,rsi
L5:
       ·  add rsp,0x8
       ·  ret
L6:
       ·  mov eax,0x0
       ·  cmp rcx,r9
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp rcx,rsi
       ·  setb r10b
       ·  and eax,r10d
       ·  ret
L7:
       ·  sub rsp,0x20
       ·  mov rax,rsi
       ·  shl rax,0x3
       ·  mov r10,rcx
       ·  shl r10,0x3
       ·  mov r11d,0x0
       ·  cmp rax,0x0
       ·  sete r11b
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15d,0x0
       ·  cmp r10,0x0
       ·  sete r15b
       ·  or r11d,r15d
       ·  mov r15,rdx
       ·  sub r15,rdi
       ·  mov QWORD PTR [rsp+0x10],r14
       ·  mov r14,rdi
       ·  sub r14,rdx
       ·  mov QWORD PTR [rsp+0x18],r13
       ·  mov r13d,0x0
       ·  cmp rax,r15
       ·  setbe r13b
       ·  mov r15d,0x0
       ·  cmp r10,r14
       ·  setbe r15b
       ·  and r13d,r15d
       ·  or r11d,r13d
       ·  cmp r11b,0x0
       ·  je L9
       ·  mov r10,r9
       ·  shl r10,0x3
       ·  mov r11d,0x0
       ·  cmp rax,0x0
       ·  sete r11b
       ·  mov r13d,0x0
       ·  cmp r10,0x0
       ·  sete r13b
       ·  or r11d,r13d
       ·  mov r13,r8
       ·  sub r13,rdi
       ·  mov r14,rdi
       ·  sub r14,r8
       ·  mov r15d,0x0
       ·  cmp rax,r13
       ·  setbe r15b
       ·  mov eax,0x0
       ·  cmp r10,r14
       ·  setbe al
       ·  and r15d,eax
       ·  or r11d,r15d
       ·  cmp r11b,0x0
       ·  je L8
       ·  mov eax,0x1
       ·  mov r13,QWORD PTR [rsp+0x18]
       ·  mov r14,QWORD PTR [rsp+0x10]
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L10
L8:
          mov eax,0x0
          cmp r10,0x0
          sete al
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
          jmp L10
L9:
          mov eax,0x0
          cmp r10,0x0
          sete al
          mov r13,QWORD PTR [rsp+0x18]
          mov r14,QWORD PTR [rsp+0x10]
          mov r15,QWORD PTR [rsp+0x8]
L10:
       ·  add rsp,0x20
       ·  ret
a call starts here:
       ·  call L7
       ·  cmp eax,0x0
       ·  jne L11
          ud2
L11:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 16.34 for this machine code.
