# add_big: a carry from one word to the next

2026-12-25 07:20 UTC, commit fe564a19a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

As fast as gcc, and the carry comes without a jump. gcc has four instructions fewer, and that costs nothing here, since each word waits for the carry of the last. This is the second form, with a buffer for the sum. The first gives back three words, and C can receive two.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 4.11 (4.10–4.11) | 4.06 (4.00–4.10) | 4.09 (3.98–4.10) | 3.54 (3.49–3.59) |
| 65,536 | 4.01 (3.94–4.02) | 3.94 (3.85–4.00) | 4.00 (3.88–4.00) | 3.48 (3.30–3.50) |
| 1,048,576 | 4.44 (4.41–4.48) | 5.61 (4.98–5.79) | 5.04 (4.86–5.61) | 3.81 (3.73–3.85) |
| instructions | 16.28 | 12.02 | 12.02 | 5.05 |
| bytes of code | 506 | 67 | 67 | 91 |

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

fn add_big(xs, ys: List<u64>, n: u64, p: n.toNat() <= xs.len(), q: n.toNat() <= ys.len()) → u64 × List<u64> {
    let mut a := Buffer::mk(xs, p);
    let mut carry := 0;
    for i in n {
        let s := a[i] + ys[i];
        let t := s + carry;
        carry := bit(s < ys[i]) | bit(t < s);
        a[i] := t;
    }
    (carry, a.items)
}

// The same with the sum in a third buffer, and its last word as the carry.
fn add_big_to(
    to, xs, ys: List<u64>,
    same_: xs.len() <= ys.len(),
    room: xs.len() < to.len(),
    small: to.len() < pow(2, 64),
) → List<u64> {
    let mut out: Buffer(u64, Succ(xs.len())) := Buffer::mk(to, room);
    let mut carry := 0;
    let mut i: u64 := 0;
    while i.toNat() < xs.len() {
        let s := xs[i] + ys[i];
        let t := s + carry;
        carry := bit(s < ys[i]) | bit(t < s);
        out[i] := t;
        i := i + 1;
    }
    out[i] := carry;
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
          int3                                    ·  test rdx,rdx
          int3                                    ·  je L2
          int3                                    ·  xor r8d,r8d
          int3                                    ·  xor eax,eax
          int3                                    ·  nop WORD PTR [rax+rax*1+0x0]
          int3                             L1:
          int3                                 1.00  mov rcx,QWORD PTR [rsi+r8*8]
          int3                                 1.00  xor r9d,r9d
          int3                                 1.00  add rcx,QWORD PTR [rdi+r8*8]
          int3                                 1.00  setb r9b
          int3                                 1.00  add rcx,rax
          int3                                 1.00  setb al
          int3                                 1.00  mov QWORD PTR [rdi+r8*8],rcx
          int3                                 1.00  add r8,0x1
          int3                                 1.00  movzx eax,al
          int3                                 1.00  or rax,r9
          int3                                 1.00  cmp rdx,r8
          int3                                 1.00  jne L1
          int3                                    ·  ret
          int3                                       nop DWORD PTR [rax+0x0]
          int3                             L2:
          int3                                       xor eax,eax
          int3                                       ret
          int3                                       cs nop WORD PTR [rax+rax*1+0x0]
          int3                                       nop DWORD PTR [rax]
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
       ·  mov QWORD PTR [rdi+rax*8],r9
       ·  mov r15,QWORD PTR [rsp]
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  add rsp,0x8
       ·  ret
L4:
       ·  mov eax,0x0
       ·  cmp rcx,r9
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp rcx,rsi
       ·  setb r10b
       ·  and eax,r10d
       ·  ret
L5:
       ·  sub rsp,0x10
       ·  mov rax,rsi
       ·  shl rax,0x3
       ·  cmp rax,0x0
       ·  jne L6
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L10
L6:
       ·  mov r10,rcx
       ·  shl r10,0x3
       ·  cmp r10,0x0
       ·  jne L7
          mov QWORD PTR [rsp],r9
          mov rax,rsi
          mov r10,rdi
          mov r11,r8
          jmp L10
L7:
       ·  mov r11,rdx
       ·  sub r11,rdi
       ·  cmp rax,r11
       ·  ja L9
       ·  mov rax,rdi
       ·  sub rax,rdx
       ·  cmp r10,rax
       ·  ja L8
       ·  mov QWORD PTR [rsp],r9
       ·  mov rax,rsi
       ·  mov r10,rdi
       ·  mov r11,r8
       ·  jmp L10
L8:
          mov eax,0x0
          jmp L14
L9:
          mov eax,0x0
          jmp L14
L10:
       ·  shl rsi,0x3
       ·  cmp rsi,0x0
       ·  je L13
       ·  shl r9,0x3
       ·  cmp r9,0x0
       ·  je L13
       ·  mov QWORD PTR [rsp+0x8],r15
       ·  mov r15,r8
       ·  sub r15,r10
       ·  cmp rsi,r15
       ·  ja L12
       ·  sub r10,r8
       ·  cmp r9,r10
       ·  ja L11
       ·  mov r15,QWORD PTR [rsp+0x8]
       ·  jmp L13
L11:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L14
L12:
          mov esi,0x0
          mov r8,r11
          mov r9,QWORD PTR [rsp]
          mov r15,QWORD PTR [rsp+0x8]
          mov r10,rsi
          mov rsi,rax
          mov rax,r10
          jmp L14
L13:
       ·  mov esi,0x1
       ·  mov r8,r11
       ·  mov r9,QWORD PTR [rsp]
       ·  mov r10,rsi
       ·  mov rsi,rax
       ·  mov rax,r10
L14:
       ·  add rsp,0x10
       ·  ret
a call starts here:
       ·  call L5
       ·  cmp eax,0x0
       ·  jne L15
          ud2
L15:
       ·  call L4
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 16.28 for this machine code.
