# lower_bound: branches that nobody can predict

2026-12-24 21:04 UTC, commit 63513ff0a  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round. Both jump on the comparison, and nobody can predict that. [By hand, without this jump](../what-if/steers/lower_bound.s), a search in the first cache takes 50 cycles, but in other programs such a choice makes it slower. The compiler can't see which it is. **This was written for older machine code, with 125.91 instructions.**

Cycles for one search: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 207.20 (194.80–218.85) | 219.32 (214.82–229.51) | 216.49 (203.33–220.72) | 210.14 (206.03–212.29) |
| 131,072 | 364.25 (343.76–373.29) | 367.59 (354.28–381.45) | 366.13 (346.43–377.81) | 360.04 (358.51–364.31) |
| 4,194,304 | 1218.01 (1156.45–1251.21) | 1218.29 (1171.78–1269.64) | 1166.40 (1006.35–1194.98) | 1203.59 (1140.76–1279.99) |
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
