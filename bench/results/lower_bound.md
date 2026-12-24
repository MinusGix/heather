# lower_bound: branches that nobody can predict

2026-12-24 05:15 UTC, commit 1b5e8903b with changes  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each round divides by 2 with `div`, which is slow and works only with two fixed registers. And it makes its test with 0s and 1s.

Cycles for one search: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 392.59 (417.80) | 212.22 (225.72) | 205.02 (213.16) | 198.82 (207.37) |
| 131,072 | 597.23 (674.95) | 355.74 (400.83) | 328.25 (360.09) | 354.47 (354.94) |
| 4,194,304 | 1737.39 (2048.92) | 1311.05 (1505.27) | 1382.21 (1509.31) | 1435.19 (1522.27) |
| instructions | 298.81 | 100.91 | 100.91 | 120.91 |
| bytes of code | 162 | 46 | 46 | 72 |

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
    1.00  mov rax,0x0                            1.00  jmp L2
    1.00  mov rsi,rdx                                  nop DWORD PTR [rax+0x0]
L2:                                          L1:
   11.00  mov r8,0x0                            10.00  mov rax,rsi
   11.00  cmp rax,rdx                           10.00  sub rax,rcx
   11.00  setb r8b                              10.00  shr rax,1
   11.00  mov r9,0x0                            10.00  add rax,rcx
   11.00  cmp rdx,rsi                           10.00  cmp DWORD PTR [rdi+rax*4],edx
   11.00  setbe r9b                             10.00  jb L3
   11.00  and r8d,r9d                            5.09  mov rsi,rax
   11.00  cmp r8b,0x0                        L2:
   11.00  je L5                                 11.00  cmp rcx,rsi
   10.00  mov r8,rdx                            11.00  jb L1
   10.00  sub r8,rax                             1.00  mov rax,rcx
   10.00  mov r9,0x2                             1.00  ret
   10.00  mov r10,rax                                  nop DWORD PTR [rax]
   10.00  mov r11,rdx                        L3:
   10.00  mov rax,r8                             4.91  lea rcx,[rax+0x1]
   10.00  mov rdx,0x0                            4.91  jmp L2
   10.00  div r9                                       xchg ax,ax
   10.00  mov r8,rax
   10.00  mov rax,r10
   10.00  mov rdx,r11
   10.00  mov r9,rax
   10.00  add r9,r8
   10.00  mov r8d,DWORD PTR [rdi+r9*4]
   10.00  cmp r8d,ecx
   10.00  jae L3
    4.91  add r9,0x1
    4.91  mov rax,r9
    4.91  jmp L4
L3:
    5.09  mov rdx,r9
L4:
   10.00  jmp L2
L5:
    1.00  ret
L6:
    1.00  mov rax,0x0
    1.00  cmp rdx,rsi
    1.00  setbe al
    1.00  ret
a call starts here:
    1.00  call L6
    1.00  cmp eax,0x0
    1.00  jne L1
          ud2
          cs nop WORD PTR [rax+rax*1+0x0]
          nop DWORD PTR [rax+0x0]
```

`code` in bench/programs.toml is `ac77c512d79abe25` for this machine code.
