# sum: one loop and one running total

2026-12-24 04:50 UTC, commit 23cbfd8b1  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The loop is there twice: once for the index and once for the total. Each round also copies the index, and clears the upper half of a word that is clear already. gcc's vectors bring another 2.5 times.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 2.82 (3.03) | 0.99 (1.00) | 0.39 (0.39) | 0.36 (0.37) |
| 131,072 | 2.84 (3.04) | 0.97 (1.04) | 0.37 (0.37) | 0.34 (0.35) |
| 4,194,304 | 11.03 (15.19) | 1.07 (1.69) | 0.51 (0.58) | 0.55 (0.56) |
| instructions | 18.04 | 5.02 | 1.23 | 2.32 |
| bytes of code | 96 | 35 | 297 | 119 |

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
       ·  mov rax,0x0                             ·  test rsi,rsi
       ·  mov rcx,0x0                             ·  je L2
L1:                                               ·  lea rcx,[rdi+rsi*4]
    1.00  cmp rax,rsi                             ·  xor eax,eax
    1.00  jae L2                                  ·  nop DWORD PTR [rax+rax*1+0x0]
    1.00  mov rdx,rax                      L1:
    1.00  add rdx,0x1                          1.00  mov edx,DWORD PTR [rdi]
    1.00  mov eax,DWORD PTR [rdi+rax*4]        1.00  add rdi,0x4
    1.00  mov eax,eax                          1.00  add rax,rdx
    1.00  add rcx,rax                          1.00  cmp rdi,rcx
    1.00  mov rax,rdx                          1.00  jne L1
    1.00  jmp L1                                  ·  ret
L2:                                                  nop
       ·  mov rax,0x0                      L2:
       ·  mov rcx,0x0                                xor eax,eax
L3:                                                  ret
    1.00  cmp rax,rsi                                cs nop WORD PTR [rax+rax*1+0x0]
    1.00  jae L4                                     nop DWORD PTR [rax]
    1.00  mov rdx,rax
    1.00  add rdx,0x1
    1.00  mov eax,DWORD PTR [rdi+rax*4]
    1.00  mov eax,eax
    1.00  add rcx,rax
    1.00  mov rax,rdx
    1.00  jmp L3
L4:
       ·  mov rax,rcx
       ·  ret
```

`code` in bench/programs.toml is `b22c0b43b615a0e7` for this machine code.
