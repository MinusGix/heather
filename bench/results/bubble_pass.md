# bubble_pass: a swap that happens half of the time

2026-12-24 04:33 UTC, commit 0d0b992e7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

This is the form that stores both words in every round. The form with an `if` around the stores is refused. gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 4.92 (4.93) | 1.26 (1.27) | 1.25 (1.27) | 4.86 (4.93) |
| 131,072 | 4.90 (4.90) | 1.17 (1.21) | 1.13 (1.20) | 4.85 (4.91) |
| 2,097,152 | 5.09 (6.27) | 1.67 (4.50) | 2.26 (5.09) | 5.27 (6.57) |
| instructions | 11.97 | 8.93 | 8.93 | 8.47 |
| bytes of code | 128 | 40 | 40 | 136 |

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
Heather                                     gcc -O2
       ·  call 4021da <bubble_pass+0x5a>           ·  cmp rsi,0x1
       ·  cmp eax,0x0                              ·  jbe L3
       ·  jne L1                                   ·  lea rcx,[rdi+rsi*4-0x4]
          ud2                                      ·  nop DWORD PTR [rax+rax*1+0x0]
L1:                                         L1:
       ·  sub rdx,0x1                           1.00  mov eax,DWORD PTR [rdi]
       ·  mov rax,0x0                           1.00  mov edx,DWORD PTR [rdi+0x4]
L2:                                             1.00  cmp edx,eax
    1.00  cmp rax,rdx                           1.00  jae L2
    1.00  jae L4                                0.97  mov DWORD PTR [rdi],edx
    1.00  mov ecx,DWORD PTR [rdi+rax*4]         0.97  mov DWORD PTR [rdi+0x4],eax
    1.00  mov r8,rax                        L2:
    1.00  add r8,0x1                            1.00  add rdi,0x4
    1.00  mov r9d,DWORD PTR [rdi+r8*4]          1.00  cmp rdi,rcx
    1.00  cmp r9d,ecx                           1.00  jne L1
    1.00  jae L3                            L3:
    0.97  mov DWORD PTR [rdi+rax*4],r9d            ·  ret
    0.97  mov DWORD PTR [rdi+r8*4],ecx                nop DWORD PTR [rax+rax*1+0x0]
    0.97  mov rax,r8
    0.97  jmp L2
L3:
    0.03  mov rax,r8
    0.03  jmp L2
L4:
       ·  mov rax,rdi
       ·  mov rdx,rsi
       ·  ret
       ·  mov rax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  mov r10,0x0
       ·  mov r11,0x0
       ·  cmp r10,rdx
       ·  setb r11b
       ·  and eax,r11d
       ·  ret
```

`code` in bench/programs.toml is `11e7ec41ccb1584a` for this machine code.
