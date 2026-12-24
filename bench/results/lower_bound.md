# lower_bound: branches that nobody can predict

2026-12-24 05:50 UTC, commit 9588fd5bc  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

One loop with one load and one division by 2, which is a shift. It has a test more than gcc's: the source asks in each round whether `hi <= n`, and nothing says yet that this holds in every round.

Cycles for one search: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 206.87 (208.66) | 211.40 (214.62) | 212.47 (213.09) | 204.74 (206.63) |
| 131,072 | 352.74 (359.87) | 357.53 (358.47) | 355.84 (359.23) | 352.60 (357.76) |
| 4,194,304 | 1132.70 (1587.94) | 1136.72 (1144.14) | 1083.23 (1182.51) | 1157.13 (1179.00) |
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
Heather                                    gcc -O2
L1:                                            1.00  xor ecx,ecx
    1.00  mov rax,0x0                          1.00  jmp L2
    1.00  mov rsi,rdx                                nop DWORD PTR [rax+0x0]
L2:                                        L1:
   11.00  cmp rax,rdx                         10.00  mov rax,rsi
   11.00  jae L4                              10.00  sub rax,rcx
   10.00  cmp rdx,rsi                         10.00  shr rax,1
   10.00  ja L4                               10.00  add rax,rcx
   10.00  mov r8,rdx                          10.00  cmp DWORD PTR [rdi+rax*4],edx
   10.00  sub r8,rax                          10.00  jb L3
   10.00  shr r8,1                             5.09  mov rsi,rax
   10.00  mov r9,rax                       L2:
   10.00  add r9,r8                           11.00  cmp rcx,rsi
   10.00  mov r8d,DWORD PTR [rdi+r9*4]        11.00  jb L1
   10.00  cmp r8d,ecx                          1.00  mov rax,rcx
   10.00  jae L3                               1.00  ret
    4.91  add r9,0x1                                 nop DWORD PTR [rax]
    4.91  mov rax,r9                       L3:
    4.91  jmp L2                               4.91  lea rcx,[rax+0x1]
L3:                                            4.91  jmp L2
    5.09  mov rdx,r9                                 xchg ax,ax
    5.09  jmp L2
L4:
    1.00  ret
L5:
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
a call starts here:
    1.00  call L5
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`code` in bench/programs.toml is `7e82ae0e221c8b71` for this machine code.
