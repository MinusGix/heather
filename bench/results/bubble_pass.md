# bubble_pass: a swap that happens half of the time

2026-12-24 17:58 UTC, commit 43e999a7d with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The stores are behind an `if`, as in C, and a round has two instructions more than gcc's: the next index is computed apart, and there is a jump over its move. That isn't what makes it slow. gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay. With an index the load waits four cycles, and Rust's code does the same. [By hand, with two `lea`](../what-if/address/bubble_pass.s), it is 1.8 cycles. **This was written for older machine code, with 10.95 instructions.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.67 (2.17) | 1.26 (1.42) | 1.27 (1.38) | 4.91 (5.84) |
| 131,072 | 1.64 (2.62) | 1.21 (2.04) | 1.21 (1.51) | 4.91 (5.85) |
| 2,097,152 | 5.75 (6.79) | 3.90 (6.67) | 5.08 (5.25) | 6.40 (8.16) |
| instructions | 11.95 | 8.93 | 8.93 | 8.47 |
| bytes of code | 132 | 40 | 40 | 136 |

## Heather, `bubble_pass` is measured

```heather
// One pass of bubble sort: the largest word goes to the end.
import std::word;
import std::data::list::buffer;

fn bubble_pass(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs), some: 0 < n) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    for i in n - 1 {
        let x = a[i];
        let y = a[i + 1];
        if y < x {
            a[i] := y;
            a[i + 1] := x;
        }
    }
    a.items
}

// The same, with both words stored in every round.
fn bubble_pass_always(xs: List<u32>, n: u64, fits: n.toNat() <= len(xs), some: 0 < n) → List<u32> {
    let mut a = Buffer::mk(xs, fits);
    for i in n - 1 {
        let x = a[i];
        let y = a[i + 1];
        a[i] := if y < x { y } else { x };
        a[i + 1] := if y < x { x } else { y };
    }
    a.items
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

void bubble_pass(uint32_t *xs, size_t n) {
    for (size_t i = 0; i + 1 < n; i++) {
        uint32_t x = xs[i], y = xs[i + 1];
        if (y < x) {
            xs[i] = y;
            xs[i + 1] = x;
        }
    }
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  cmp rsi,0x1
       ·  sub rdx,0x1                               ·  jbe L3
       ·  mov eax,0x0                               ·  lea rcx,[rdi+rsi*4-0x4]
       ·  cmp rax,rdx                               ·  nop DWORD PTR [rax+rax*1+0x0]
       ·  jae L4                             L1:
L2:                                              1.00  mov eax,DWORD PTR [rdi]
    1.00  lea rcx,[rdi+rax*4]                    1.00  mov edx,DWORD PTR [rdi+0x4]
    1.00  mov ecx,DWORD PTR [rcx]                1.00  cmp edx,eax
    1.00  lea r8,[rax+0x1]                       1.00  jae L2
    1.00  mov r9d,DWORD PTR [rdi+r8*4]           0.97  mov DWORD PTR [rdi],edx
    1.00  cmp r9d,ecx                            0.97  mov DWORD PTR [rdi+0x4],eax
    1.00  jae L3                             L2:
    0.97  mov DWORD PTR [rdi+rax*4],r9d          1.00  add rdi,0x4
    0.97  lea rax,[rdi+r8*4]                     1.00  cmp rdi,rcx
    0.97  mov DWORD PTR [rax],ecx                1.00  jne L1
    0.97  mov rax,r8                         L3:
    0.97  cmp rax,rdx                               ·  ret
    0.97  jb L2                                        nop DWORD PTR [rax+rax*1+0x0]
       ·  jmp L4
L3:
    0.03  mov rax,r8
    0.03  cmp rax,rdx
    0.03  jb L2
L4:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
L5:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp rdx,0x0
       ·  seta r10b
       ·  and eax,r10d
       ·  ret
a call starts here:
       ·  call L5
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 11.95 for this machine code.
