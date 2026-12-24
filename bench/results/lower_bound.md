# lower_bound: branches that nobody can predict

2026-12-24 04:33 UTC, commit 0d0b992e7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there three times, for a function that returns one word. Each round divides by 2 with `div`, makes its test with 0s and 1s, and loads and compares the middle twice. **This was written for older machine code.**

Cycles for one search: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 205.42 (208.29) | 211.70 (213.35) | 211.88 (213.46) | 203.56 (207.98) |
| 131,072 | 355.90 (360.39) | 358.87 (359.99) | 357.44 (358.99) | 353.31 (357.29) |
| 4,194,304 | 1120.24 (1190.34) | 1116.47 (1222.42) | 1135.47 (1180.52) | 1130.86 (1154.44) |
| instructions | 156.91 | 100.91 | 100.91 | 120.91 |
| bytes of code | 107 | 46 | 46 | 72 |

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
Heather                                     gcc -O2
    1.00  call 40225d <lower_bound+0x5d>        1.00  xor ecx,ecx
    1.00  cmp eax,0x0                           1.00  jmp L2
    1.00  jne L1                                      nop DWORD PTR [rax+0x0]
          ud2                               L1:
L1:                                            10.00  mov rax,rsi
    1.00  mov rax,0x0                          10.00  sub rax,rcx
    1.00  mov rsi,rdx                          10.00  shr rax,1
L2:                                            10.00  add rax,rcx
   11.00  cmp rax,rdx                          10.00  cmp DWORD PTR [rdi+rax*4],edx
   11.00  jae L4                               10.00  jb L3
   10.00  cmp rdx,rsi                           5.09  mov rsi,rax
   10.00  ja L4                             L2:
   10.00  mov r8,rdx                           11.00  cmp rcx,rsi
   10.00  sub r8,rax                           11.00  jb L1
   10.00  shr r8,1                              1.00  mov rax,rcx
   10.00  mov r9,rax                            1.00  ret
   10.00  add r9,r8                                   nop DWORD PTR [rax]
   10.00  mov r8d,DWORD PTR [rdi+r9*4]      L3:
   10.00  cmp r8d,ecx                           4.91  lea rcx,[rax+0x1]
   10.00  jae L3                                4.91  jmp L2
    4.91  add r9,0x1                                  xchg ax,ax
    4.91  mov rax,r9
    4.91  jmp L2
L3:
    5.09  mov rdx,r9
    5.09  jmp L2
L4:
    1.00  ret
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `37baee3f479d7d23` for this machine code.
