# lower_bound: branches that nobody can predict

2026-12-24 10:29 UTC, commit 99bbe3464 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same steps as gcc's, and the test `hi <= n` of the source is gone, since the optimizer finds that it holds in every round. Both jump on the comparison, and nobody can predict that. [By hand, without this jump](../what-if/steers/lower_bound.s), a search in the first cache takes 50 cycles, but in other programs such a choice makes it slower. The compiler can't see which it is.

Cycles for one search: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 199.24 (200.50) | 212.51 (214.01) | 212.10 (213.78) | 205.36 (206.43) |
| 131,072 | 346.40 (350.42) | 356.99 (358.12) | 356.33 (358.21) | 351.62 (366.84) |
| 4,194,304 | 1014.16 (1078.73) | 1150.92 (1172.20) | 1084.27 (1197.15) | 1136.09 (1153.52) |
| instructions | 125.91 | 100.91 | 100.91 | 120.91 |
| bytes of code | 91 | 46 | 46 | 72 |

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
    1.00  cmp rax,rdx                                nop DWORD PTR [rax+0x0]
    1.00  jae L5                           L1:
L2:                                           10.00  mov rax,rsi
   10.00  mov rsi,rdx                         10.00  sub rax,rcx
   10.00  sub rsi,rax                         10.00  shr rax,1
   10.00  shr rsi,1                           10.00  add rax,rcx
   10.00  mov r8,rax                          10.00  cmp DWORD PTR [rdi+rax*4],edx
   10.00  add r8,rsi                          10.00  jb L3
   10.00  mov esi,DWORD PTR [rdi+r8*4]         5.09  mov rsi,rax
   10.00  cmp esi,ecx                      L2:
   10.00  jae L3                              11.00  cmp rcx,rsi
    4.91  lea rax,[r8+0x1]                    11.00  jb L1
    4.91  jmp L4                               1.00  mov rax,rcx
L3:                                            1.00  ret
    5.09  mov rdx,r8                                 nop DWORD PTR [rax]
L4:                                        L3:
   10.00  cmp rax,rdx                          4.91  lea rcx,[rax+0x1]
   10.00  jb L2                                4.91  jmp L2
L5:                                                  xchg ax,ax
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

`instructions` in bench/programs.toml is 125.91 for this machine code.
