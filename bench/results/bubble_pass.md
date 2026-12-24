# bubble_pass: a swap that happens half of the time

2026-12-24 04:50 UTC, commit 23cbfd8b1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

This is the form that stores both words in every round. The form with an `if` around the stores is refused. gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 4.93 (5.66) | 1.26 (1.34) | 1.27 (1.53) | 4.87 (5.85) |
| 131,072 | 4.96 (5.54) | 1.16 (1.21) | 1.17 (1.56) | 4.91 (5.93) |
| 2,097,152 | 7.79 (10.31) | 5.13 (6.24) | 5.64 (7.66) | 6.73 (8.90) |
| instructions | 17.95 | 8.93 | 8.93 | 8.47 |
| bytes of code | 151 | 40 | 40 | 136 |

The compiler refuses `bubble_pass`:

```
it needs a buffer as it was before it changed, in a loop or after a call
```

## Heather, `bubble_pass_always` is measured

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
Heather                                     gcc -O2
L1:                                                ·  cmp rsi,0x1
       ·  sub rdx,0x1                              ·  jbe L3
       ·  mov rax,0x0                              ·  lea rcx,[rdi+rsi*4-0x4]
L2:                                                ·  nop DWORD PTR [rax+rax*1+0x0]
    1.00  cmp rax,rdx                       L1:
    1.00  jae L7                                1.00  mov eax,DWORD PTR [rdi]
    1.00  mov rcx,rax                           1.00  mov edx,DWORD PTR [rdi+0x4]
    1.00  add rcx,0x1                           1.00  cmp edx,eax
    1.00  mov r8d,DWORD PTR [rdi+rax*4]         1.00  jae L2
    1.00  mov r9d,DWORD PTR [rdi+rcx*4]         0.97  mov DWORD PTR [rdi],edx
    1.00  cmp r9d,r8d                           0.97  mov DWORD PTR [rdi+0x4],eax
    1.00  jae L3                            L2:
    0.97  mov r10,r9                            1.00  add rdi,0x4
    0.97  jmp L4                                1.00  cmp rdi,rcx
L3:                                             1.00  jne L1
    0.03  mov r10,r8                        L3:
L4:                                                ·  ret
    1.00  mov DWORD PTR [rdi+rax*4],r10d              nop DWORD PTR [rax+rax*1+0x0]
    1.00  cmp r9d,r8d
    1.00  jae L5
    0.97  mov rax,r8
    0.97  jmp L6
L5:
    0.03  mov rax,r9
L6:
    1.00  mov DWORD PTR [rdi+rcx*4],eax
    1.00  mov rax,rcx
    1.00  jmp L2
L7:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
L8:
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  mov r10,0x0
       ·  mov r11,0x0
       ·  cmp r10,rdx
       ·  setb r11b
       ·  and eax,r11d
       ·  ret
a call starts here:
       ·  call L8
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `18b86bc6d71dcf43` for this machine code.
