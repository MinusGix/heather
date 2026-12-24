# lower_bound: branches that nobody can predict

2026-12-24 20:32 UTC, commit 72f2826f6  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round. Both jump on the comparison, and nobody can predict that. [By hand, without this jump](../what-if/steers/lower_bound.s), a search in the first cache takes 50 cycles, but in other programs such a choice makes it slower. The compiler can't see which it is. **This was written for older machine code, with 125.91 instructions.**

Cycles for one search: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 209.71 (204.07–218.81) | 219.57 (214.92–229.28) | 216.26 (215.04–229.17) | 207.85 (205.29–211.04) |
| 131,072 | 363.80 (358.48–373.83) | 368.73 (362.17–382.54) | 369.50 (358.85–378.14) | 357.83 (354.30–364.27) |
| 4,194,304 | 1421.98 (1312.14–1476.86) | 1340.84 (1314.42–1451.70) | 1382.48 (1311.27–1450.32) | 1408.64 (1336.19–1423.65) |
| instructions | 111.34 | 100.91 | 100.91 | 120.91 |
| bytes of code | 148 | 46 | 46 | 72 |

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
Heather                                      gcc -O2
          int3                                   1.00  xor ecx,ecx
          int3                                   1.00  jmp L2
          int3                                         nop DWORD PTR [rax+0x0]
          int3                               L1:
          int3                                  10.00  mov rax,rsi
          int3                                  10.00  sub rax,rcx
          int3                                  10.00  shr rax,1
          int3                                  10.00  add rax,rcx
          int3                                  10.00  cmp DWORD PTR [rdi+rax*4],edx
          int3                                  10.00  jb L3
          int3                                   5.09  mov rsi,rax
          int3                               L2:
          int3                                  11.00  cmp rcx,rsi
          int3                                  11.00  jb L1
          int3                                   1.00  mov rax,rcx
          int3                                   1.00  ret
          int3                                         nop DWORD PTR [rax]
          int3                               L3:
          int3                                   4.91  lea rcx,[rax+0x1]
          int3                                   4.91  jmp L2
          int3                                         xchg ax,ax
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
          int3
          int3
          int3
          int3
          int3
          int3
          int3
L1:
    1.00  mov eax,0x0
    1.00  cmp rax,rdx
    1.00  jae L4
L2:
   10.00  mov rsi,rdx
   10.00  sub rsi,rax
   10.00  shr rsi,1
   10.00  add rsi,rax
   10.00  mov r8d,DWORD PTR [rdi+rsi*4]
   10.00  cmp r8d,ecx
   10.00  jae L3
    4.91  lea rax,[rsi+0x1]
    4.91  cmp rax,rdx
    4.91  jb L2
    0.34  jmp L4
L3:
    5.09  mov rdx,rsi
    5.09  cmp rax,rdx
    5.09  jb L2
L4:
    1.00  ret
L5:
    1.00  mov eax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
a call starts here:
    1.00  call L5
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 111.34 for this machine code.
