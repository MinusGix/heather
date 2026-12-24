# sum: one loop and one running total

2026-12-24 14:16 UTC, commit 53cc62933  
Intel(R) Xeon(R) Processor @ 2.80GHz, family 6 model 85, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The same loop as gcc's, instruction for instruction. gcc's vectors bring another 2.5 times.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 1.02 (1.43) | 1.43 (1.97) | 0.39 (0.39) | 0.52 (0.56) |
| 131,072 | 0.98 (1.43) | 1.40 (1.93) | 0.36 (0.37) | 0.55 (0.66) |
| 4,194,304 | 1.70 (2.44) | 1.81 (2.10) | 0.48 (0.95) | 1.33 (1.74) |
| instructions | 5.03 | 5.02 | 1.23 | 2.32 |
| bytes of code | 48 | 35 | 297 | 119 |

## Heather

```heather
// Add up a list of words.
import std::word;

fn sum(xs: List<u32>) → u64 {
    let mut total = 0;
    for x in xs {
        total := total + x.resize(64);
    }
    total
}

// The answer is the sum of the numbers, if that fits in a word.
theorem sum_adds(xs: List<u32>, fits: sum_map(xs, BitVec::toNat) < 2 ^ 64): sum(xs).toNat() == sum_map(xs, BitVec::toNat) {
    apply Loop::each_rule(sum::loop, Refl(), λ rest total => sum_map(rest, BitVec::toNat) + total.toNat() == sum_map(xs, BitVec::toNat), start = by omega);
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
