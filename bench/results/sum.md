# sum: one loop and one running total

2026-12-24 20:42 UTC, commit 54044eeb5 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same loop as gcc's, instruction for instruction. gcc's vectors bring another 2.5 times.

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.00 (0.94–1.02) | 1.01 (0.98–1.02) | 0.39 (0.37–0.40) | 0.37 (0.36–0.38) |
| 131,072 | 1.00 (1.00–1.00) | 1.00 (0.98–1.00) | 0.37 (0.34–0.38) | 0.35 (0.35–0.35) |
| 4,194,304 | 1.09 (1.07–1.12) | 1.07 (1.02–1.08) | 0.52 (0.49–0.52) | 0.54 (0.53–0.55) |
| instructions | 5.02 | 5.02 | 1.23 | 2.32 |
| bytes of code | 42 | 35 | 297 | 119 |

## Heather

```heather
// Add up a list of words.
import std::data::list::sum;
import std::word;

fn sum(xs: List<u32>) → u64 {
    let mut total = 0;
    for x in xs {
        total := total + x.resize(64);
    }
    total
}

// The answer is the sum of the numbers, if that fits in a word.
theorem sum_adds(xs: List<u32>, fits: Fits<u64>(xs.sum(BitVec::toNat))): sum(xs).toNat() == xs.sum(BitVec::toNat) {
    apply Loop::each_rule(sum::loop, Refl(), λ rest total => rest.sum(BitVec::toNat) + total.toNat() == xs.sum(BitVec::toNat), start = by omega);
    ?keeps := λ x rest total before => {
        have next: (total + x.resize(64)).toNat() == total.toNat() + x.toNat() := by omega;
        by omega
    };
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t sum(const uint32_t *xs, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                    gcc -O2
       ·  mov eax,0x0                             ·  test rsi,rsi
       ·  mov ecx,0x0                             ·  je L2
       ·  cmp rax,rsi                             ·  lea rcx,[rdi+rsi*4]
       ·  jae L2                                  ·  xor eax,eax
L1:                                               ·  nop DWORD PTR [rax+rax*1+0x0]
    1.00  mov edx,DWORD PTR [rdi+rax*4]    L1:
    1.00  add rax,0x1                          1.00  mov edx,DWORD PTR [rdi]
    1.00  add rcx,rdx                          1.00  add rdi,0x4
    1.00  cmp rax,rsi                          1.00  add rax,rdx
    1.00  jb L1                                1.00  cmp rdi,rcx
L2:                                            1.00  jne L1
       ·  mov rax,rcx                             ·  ret
       ·  ret                                        nop
          nop WORD PTR [rax+rax*1+0x0]     L2:
                                                     xor eax,eax
                                                     ret
                                                     cs nop WORD PTR [rax+rax*1+0x0]
                                                     nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 5.02 for this machine code.
