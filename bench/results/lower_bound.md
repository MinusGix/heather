# lower_bound: branches that nobody can predict

2026-12-24 07:54 UTC, commit 84e85d848  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop with one load and one division by 2, which is a shift. It has a test more than gcc's: the source asks in each round whether `hi <= n`, and nothing says yet that this holds in every round. **This was written for older machine code.**

Cycles for one search: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 210.34 (214.81) | 211.45 (213.25) | 212.93 (213.65) | 205.94 (206.67) |
| 131,072 | 360.31 (368.92) | 358.92 (359.63) | 359.00 (362.45) | 346.21 (357.48) |
| 4,194,304 | 1320.02 (1471.48) | 1263.70 (1460.40) | 1360.02 (1403.39) | 1306.40 (1451.34) |
| instructions | 146.91 | 100.91 | 100.91 | 120.91 |
| bytes of code | 104 | 46 | 46 | 72 |

## Heather

```heather
// The first place in a sorted list that isn't below `c`.
import std::word;

// The test says `hi <= n` in each round, since nothing else keeps it for `omega`.
fn lower_bound(xs: List<u32>, n: u64, c: u32, fits: n.toNat() <= len(xs)) → u64 {
    let mut lo = 0;
    let mut hi = n;
    while lo < hi && hi <= n {
        let m = lo + (hi - lo) / 2;
        if xs[m] < c {
            lo := m + 1;
        } else {
            hi := m;
        }
    }
    lo
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

size_t lower_bound(const uint32_t *xs, size_t n, uint32_t c) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t m = lo + (hi - lo) / 2;
        if (xs[m] < c) lo = m + 1; else hi = m;
    }
    return lo;
}
```

## Machine code

In front of each instruction is how often it runs for one search. A dot stands for a few times in all, and nothing for never.

```
Heather                                    gcc -O2
L1:                                            1.00  xor ecx,ecx
    1.00  mov eax,0x0                          1.00  jmp L2
    1.00  mov rsi,rdx                                nop DWORD PTR [rax+0x0]
    1.00  cmp rax,rdx                      L1:
    1.00  jae L5                              10.00  mov rax,rsi
L2:                                           10.00  sub rax,rcx
   10.00  cmp rdx,rsi                         10.00  shr rax,1
   10.00  ja L5                               10.00  add rax,rcx
   10.00  mov r8,rdx                          10.00  cmp DWORD PTR [rdi+rax*4],edx
   10.00  sub r8,rax                          10.00  jb L3
   10.00  shr r8,1                             5.09  mov rsi,rax
   10.00  mov r9,rax                       L2:
   10.00  add r9,r8                           11.00  cmp rcx,rsi
   10.00  mov r8d,DWORD PTR [rdi+r9*4]        11.00  jb L1
   10.00  cmp r8d,ecx                          1.00  mov rax,rcx
   10.00  jae L3                               1.00  ret
    4.91  lea rax,[r9+0x1]                           nop DWORD PTR [rax]
    4.91  jmp L4                           L3:
L3:                                            4.91  lea rcx,[rax+0x1]
    5.09  mov rdx,r9                           4.91  jmp L2
L4:                                                  xchg ax,ax
   10.00  cmp rax,rdx
   10.00  jb L2
L5:
    1.00  ret
L6:
    1.00  mov eax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
a call starts here:
    1.00  call L6
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `9545964622ab56c4` for this machine code.
