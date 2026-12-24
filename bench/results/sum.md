# sum: one loop and one running total

2026-12-24 16:25 UTC, commit f5219e863 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same loop as gcc's, instruction for instruction. gcc's vectors bring another 2.5 times.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.98 (1.00) | 0.98 (1.00) | 0.38 (0.39) | 0.36 (0.37) |
| 131,072 | 0.98 (1.22) | 0.98 (1.06) | 0.34 (0.38) | 0.34 (0.38) |
| 4,194,304 | 1.07 (4.03) | 1.07 (4.07) | 0.51 (0.54) | 0.71 (1.10) |
| instructions | 5.03 | 5.02 | 1.23 | 2.32 |
| bytes of code | 48 | 35 | 297 | 119 |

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
theorem sum_adds(xs: List<u32>, fits: xs.sum(BitVec::toNat) < 2 ^ 64): sum(xs).toNat() == xs.sum(BitVec::toNat) {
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
L1:                                               ·  test rsi,rsi
       ·  mov eax,0x0                             ·  je L2
       ·  mov ecx,0x0                             ·  lea rcx,[rdi+rsi*4]
       ·  cmp rax,rsi                             ·  xor eax,eax
       ·  jae L3                                  ·  nop DWORD PTR [rax+rax*1+0x0]
L2:                                        L1:
    1.00  mov edx,DWORD PTR [rdi+rax*4]        1.00  mov edx,DWORD PTR [rdi]
    1.00  add rax,0x1                          1.00  add rdi,0x4
    1.00  add rcx,rdx                          1.00  add rax,rdx
    1.00  cmp rax,rsi                          1.00  cmp rdi,rcx
    1.00  jb L2                                1.00  jne L1
L3:                                               ·  ret
       ·  mov rax,rcx                                nop
       ·  ret                              L2:
a call starts here:                                  xor eax,eax
       ·  cld                                        ret
       ·  jmp L1                                     cs nop WORD PTR [rax+rax*1+0x0]
                                                     nop DWORD PTR [rax]
```

`instructions` in bench/programs.toml is 5.03 for this machine code.
