# lower_bound: branches that nobody can predict

2026-12-24 16:25 UTC, commit f5219e863 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round. Both jump on the comparison, and nobody can predict that. [By hand, without this jump](../what-if/steers/lower_bound.s), a search in the first cache takes 50 cycles, but in other programs such a choice makes it slower. The compiler can't see which it is. **This was written for older machine code, with 125.91 instructions.**

Cycles for one search: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 213.26 (247.73) | 207.41 (212.70) | 212.00 (213.37) | 208.25 (231.26) |
| 131,072 | 353.23 (414.96) | 349.78 (359.83) | 357.35 (361.76) | 346.95 (399.34) |
| 4,194,304 | 1296.24 (2369.95) | 1160.93 (2191.44) | 1113.21 (2185.31) | 1171.06 (1954.47) |
| instructions | 122.34 | 100.91 | 100.91 | 120.91 |
| bytes of code | 101 | 46 | 46 | 72 |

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
L1:                                              1.00  xor ecx,ecx
    1.00  mov eax,0x0                            1.00  jmp L2
    1.00  cmp rax,rdx                                  nop DWORD PTR [rax+0x0]
    1.00  jae L4                             L1:
L2:                                             10.00  mov rax,rsi
   10.00  mov rsi,rdx                           10.00  sub rax,rcx
   10.00  sub rsi,rax                           10.00  shr rax,1
   10.00  shr rsi,1                             10.00  add rax,rcx
   10.00  mov r8,rax                            10.00  cmp DWORD PTR [rdi+rax*4],edx
   10.00  add r8,rsi                            10.00  jb L3
   10.00  mov esi,DWORD PTR [rdi+r8*4]           5.09  mov rsi,rax
   10.00  cmp esi,ecx                        L2:
   10.00  jae L3                                11.00  cmp rcx,rsi
    4.91  lea rax,[r8+0x1]                      11.00  jb L1
    4.91  cmp rax,rdx                            1.00  mov rax,rcx
    4.91  jb L2                                  1.00  ret
    0.34  jmp L4                                       nop DWORD PTR [rax]
L3:                                          L3:
    5.09  mov rdx,r8                             4.91  lea rcx,[rax+0x1]
    5.09  cmp rax,rdx                            4.91  jmp L2
    5.09  jb L2                                        xchg ax,ax
L4:
    1.00  ret
L5:
    1.00  mov eax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
a call starts here:
    1.00  cld
    1.00  call L5
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`instructions` in bench/programs.toml is 122.34 for this machine code.
