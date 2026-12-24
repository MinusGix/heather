# bubble_pass: a swap that happens half of the time

2026-12-24 03:29 UTC, commit aaa56536a  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

This is the form that stores both words in every round. The form with an `if` around the stores is refused. gcc addresses the words with a pointer, and then this processor hands a stored word to the next load without delay. **This was written for older machine code.**

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 4.83 (5.53) | 1.39 (1.43) | 1.28 (1.47) | 4.68 (5.83) |
| 131,072 | 4.83 (5.75) | 1.57 (2.05) | 1.52 (1.70) | 4.54 (5.51) |
| 2,097,152 | 6.41 (7.44) | 3.64 (5.34) | 4.57 (5.45) | 6.14 (9.07) |
| instructions | 11.93 | 8.93 | 8.93 | 8.47 |
| bytes of code | 67 | 40 | 40 | 136 |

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
       ·  sub rdx,0x1                               ·  cmp rsi,0x1
       ·  mov rax,0x0                               ·  jbe L3
L1:                                                 ·  lea rcx,[rdi+rsi*4-0x4]
    1.00  cmp rax,rdx                               ·  nop DWORD PTR [rax+rax*1+0x0]
    1.00  jae L3                             L1:
    1.00  mov rcx,rax                            1.00  mov eax,DWORD PTR [rdi]
    1.00  add rcx,0x1                            1.00  mov edx,DWORD PTR [rdi+0x4]
    1.00  mov r8d,DWORD PTR [rdi+rax*4]          1.00  cmp edx,eax
    1.00  mov r9d,DWORD PTR [rdi+rcx*4]          1.00  jae L2
    1.00  cmp r9d,r8d                            0.97  mov DWORD PTR [rdi],edx
    1.00  jae L2                                 0.97  mov DWORD PTR [rdi+0x4],eax
    0.97  mov DWORD PTR [rdi+rax*4],r9d      L2:
    0.97  mov DWORD PTR [rdi+rcx*4],r8d          1.00  add rdi,0x4
L2:                                              1.00  cmp rdi,rcx
    1.00  mov rax,rcx                            1.00  jne L1
    1.00  jmp L1                             L3:
L3:                                                 ·  ret
       ·  mov rax,rdi                                  nop DWORD PTR [rax+rax*1+0x0]
       ·  mov rdx,rsi
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax]
```

`code` in bench/programs.toml is `80ce0225177763d4` for this machine code.
