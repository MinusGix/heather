# add_big: a carry from one word to the next

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The compiler needs the buffer and the carry from one loop, and makes two. The reader's branch has repaired this, and then C can't take the three words that come back. The second form has a store right after a loop. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 1,024 | 14.71 (16.51) | 3.89 (4.01) | 3.44 (4.01) | 3.41 (3.51) |
| 65,536 | 14.73 (20.10) | 3.70 (3.92) | 3.78 (3.92) | 3.20 (3.43) |
| 1,048,576 | 18.33 (22.61) | 4.61 (4.88) | 4.86 (6.24) | 3.70 (4.00) |
| instructions | 19.59 | 12.02 | 12.02 | 5.05 |
| bytes of code | 173 | 67 | 67 | 91 |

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
       ·  sub rsp,0x10                            ·  test rdx,rdx
       ·  mov rax,0x0                             ·  je L2
       ·  mov r9,0x0                              ·  xor r8d,r8d
L1:                                               ·  xor eax,eax
    1.00  cmp rax,rcx                             ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  jae L6                           L1:
    1.00  mov r10,QWORD PTR [rdx+rax*8]        1.00  mov rcx,QWORD PTR [rsi+r8*8]
    1.00  mov r11,QWORD PTR [r8+rax*8]         1.00  xor r9d,r9d
    1.00  add r10,r11                          1.00  add rcx,QWORD PTR [rdi+r8*8]
    1.00  mov QWORD PTR [rsp+0x8],rsi          1.00  setb r9b
    1.00  mov rsi,r10                          1.00  add rcx,rax
    1.00  add rsi,r9                           1.00  setb al
    1.00  cmp r10,r11                          1.00  mov QWORD PTR [rdi+r8*8],rcx
    1.00  jae L2                               1.00  add r8,0x1
    0.42  mov r9,0x1                           1.00  movzx eax,al
    0.42  jmp L3                               1.00  or rax,r9
L2:                                            1.00  cmp rdx,r8
    0.58  mov r9,0x0                           1.00  jne L1
L3:                                               ·  ret
    1.00  cmp rsi,r10                                nop DWORD PTR [rax+0x0]
    1.00  jae L4                           L2:
    0.11  mov r10,0x1                                xor eax,eax
    0.11  jmp L5                                     ret
L4:                                                  cs nop WORD PTR [rax+rax*1+0x0]
    0.89  mov r10,0x0                                nop DWORD PTR [rax]
L5:
    1.00  or r9,r10
    1.00  mov QWORD PTR [rdi+rax*8],rsi
    1.00  add rax,0x1
    1.00  mov rsi,QWORD PTR [rsp+0x8]
    1.00  jmp L1
L6:
       ·  mov rdx,r9
       ·  mov r8,rsi
       ·  mov rsi,rdi
       ·  mov rdi,r8
       ·  cmp rax,rcx
       ·  ja L7
       ·  mov QWORD PTR [rsi+rax*8],rdx
       ·  mov rax,rsi
       ·  mov rdx,rdi
       ·  jmp L8
L7:
          mov rax,rsi
          mov rdx,rdi
L8:
       ·  add rsp,0x10
       ·  ret
          nop DWORD PTR [rax]
```

`code` in bench/programs.toml is `286677811f819e3e` for this machine code.
