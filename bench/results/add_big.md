# add_big: a carry from one word to the next

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, and the carry comes without a jump. gcc has four instructions fewer, and that costs nothing here, since each word waits for the carry of the last. This is the second form, with a buffer for the sum. The first gives back three words, and C can receive two.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 3.99 (3.88–4.07) | 3.91 (3.69–4.09) | 3.97 (3.80–4.09) | 3.55 (3.38–3.59) |
| 65,536 | 4.00 (3.69–4.06) | 3.88 (3.78–3.96) | 3.87 (3.59–4.00) | 3.42 (3.02–3.50) |
| 1,048,576 | 4.43 (4.24–4.56) | 4.13 (4.01–4.41) | 4.22 (4.19–4.24) | 3.65 (3.50–3.72) |
| instructions | 16.29 | 12.02 | 12.02 | 5.05 |
| bytes of code | 530 | 67 | 67 | 91 |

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
          int3                                      ·  test rdx,rdx
          int3                                      ·  je L2
          int3                                      ·  xor r8d,r8d
          int3                                      ·  xor eax,eax
          int3                                      ·  nop WORD PTR [rax+rax*1+0x0]
          int3                               L1:
          int3                                   1.00  mov rcx,QWORD PTR [rsi+r8*8]
          int3                                   1.00  xor r9d,r9d
          int3                                   1.00  add rcx,QWORD PTR [rdi+r8*8]
          int3                                   1.00  setb r9b
          int3                                   1.00  add rcx,rax
          int3                                   1.00  setb al
          int3                                   1.00  mov QWORD PTR [rdi+r8*8],rcx
          int3                                   1.00  add r8,0x1
          int3                                   1.00  movzx eax,al
          int3                                   1.00  or rax,r9
          int3                                   1.00  cmp rdx,r8
          int3                                   1.00  jne L1
          int3                                      ·  ret
          int3                                         nop DWORD PTR [rax+0x0]
          int3                               L2:
          int3                                         xor eax,eax
          int3                                         ret
          int3                                         cs nop WORD PTR [rax+rax*1+0x0]
          int3                                         nop DWORD PTR [rax]
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
          int3
L1:
       ·  sub rsp,0x8
       ·  mov eax,0x0
       ·  mov r9d,0x0
       ·  mov QWORD PTR [rsp],r15
       ·  cmp rax,rcx
       ·  jae L3
L2:
    1.00  mov r10,QWORD PTR [rdx+rax*8]
    1.00  mov r11,QWORD PTR [r8+rax*8]
    1.00  add r10,r11
    1.00  add r9,r10
    1.00  mov QWORD PTR [rdi+rax*8],r9
    1.00  mov r15d,0x0
    1.00  cmp r10,r11
    1.00  setb r15b
    1.00  mov r11d,0x0
    1.00  cmp r9,r10
    1.00  setb r11b
    1.00  or r15,r11
    1.00  add rax,0x1
    1.00  mov r9,r15
    1.00  cmp rax,rcx
    1.00  jb L2
L3:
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
       ·  sub rsp,0x10
       ·  mov rax,rsi
       ·  shl rax,0x3
       ·  cmp rax,0x0
       ·  jne L8
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L12
L8:
       ·  mov r10,rcx
       ·  shl r10,0x3
       ·  cmp r10,0x0
       ·  jne L9
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L12
L9:
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L11
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  ja L10
       ·  mov QWORD PTR [rsp],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,r8
       ·  jmp L12
L10:
          mov eax,0x0
          jmp L16
L11:
          mov eax,0x0
          jmp L16
L12:
       ·  shl rsi,0x3
       ·  cmp rsi,0x0
       ·  je L15
       ·  shl r9,0x3
       ·  cmp r9,0x0
       ·  je L15
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,r8
       ·  sub r15,r10
       ·  cmp rsi,r15
       ·  ja L14
       ·  sub r10,r8
       ·  cmp r9,r10
       ·  ja L13
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L15
L13:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L16
L14:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L16
L15:
       ·  mov esi,0x1
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov r10,rsi
       ·  mov rsi,rax
       ·  mov rax,r10
L16:
       ·  add rsp,0x10
       ·  ret
a call starts here:
       ·  call L7
       ·  cmp eax,0x0
       ·  jne L17
          ud2
L17:
       ·  call L6
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 16.29 for this machine code.
