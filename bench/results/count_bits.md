# count_bits: an instruction that not every processor has

2026-12-24 14:16 UTC, commit 53cc62933  
Intel(R) Xeon(R) Processor @ 2.80GHz, family 6 model 85, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each word is counted with masks and a multiplication, in place. gcc calls a function that does the same, since not every processor has `popcnt`. With that instruction it would take 1.2 cycles for a word.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 2,048 | 5.54 (6.45) | 6.65 (6.93) | 1.98 (2.96) | 2.43 (2.69) |
| 65,536 | 5.51 (10.65) | 6.45 (7.12) | 1.97 (3.01) | 2.27 (3.19) |
| 2,097,152 | 6.80 (12.04) | 7.63 (14.27) | 2.51 (5.08) | 3.28 (5.03) |
| instructions | 25.03 | 28.05 | 6.02 | 8.83 |
| bytes of code | 148 | 74 | 43 | 386 |

## Heather, `count_bits` is measured

```heather
// How many bits are set in a list of words.
import std::word;
import std::data::bitvec::count;

fn count_bits(xs: List<u64>) → u64 {
    let mut total = 0;
    for x in xs {
        total := total + x.popcount();
    }
    total
}

// The answer is how many bits are set in all the words, if that fits in a word.
theorem count_bits_adds(xs: List<u64>, fits: sum_map(xs, BitVec::count_ones) < 2 ^ 64): count_bits(xs).toNat() == sum_map(xs, BitVec::count_ones) {
    apply Loop::each_rule(count_bits::loop, Refl(), λ rest total => sum_map(rest, BitVec::count_ones) + total.toNat() == sum_map(xs, BitVec::count_ones), start = by omega);
    ?keeps := λ x rest total before => {
        have here: x.popcount().toNat() == x.count_ones() := BitVec::popcount_toNat(x);
        have next: (total + x.popcount()).toNat() == total.toNat() + x.count_ones() := by omega;
        by omega
    };
}

// The same without an instruction for it, by adding up neighbours.
fn ones(x: u64) → u64 {
    let a = x - ((x >> 1) & 0x5555555555555555);
    let b = (a & 0x3333333333333333) + ((a >> 2) & 0x3333333333333333);
    let c = (b + (b >> 4)) & 0x0f0f0f0f0f0f0f0f;
    (c * 0x0101010101010101) >> 56
}

fn count_bits_by_hand(xs: List<u64>) → u64 {
    let mut total = 0;
    for x in xs {
        total := total + ones(x);
    }
    total
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint64_t count_bits(const uint64_t *xs, size_t n) {
    uint64_t total = 0;
    for (size_t i = 0; i < n; i++) total += (uint64_t)__builtin_popcountll(xs[i]);
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                      gcc -O2
L1:                                                 ·  push r12
       ·  mov eax,0x0                               ·  push rbp
       ·  mov ecx,0x0                               ·  push rbx
       ·  cmp rax,rsi                               ·  test rsi,rsi
       ·  jae L3                                    ·  je L2
L2:                                                 ·  mov rbx,rdi
    1.00  mov rdx,QWORD PTR [rdi+rax*8]             ·  lea r12,[rdi+rsi*8]
    1.00  add rax,0x1                               ·  xor ebp,ebp
    1.00  mov r8,rdx                                ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  shr r8,1                           L1:
    1.00  movabs r9,0x5555555555555555           1.00  mov rdi,QWORD PTR [rbx]
    1.00  and r8,r9                              1.00  add rbx,0x8
    1.00  sub rdx,r8                             1.00  call <__popcountdi2>
    1.00  mov r8,rdx                             1.00  cdqe
    1.00  shr r8,0x2                             1.00  add rbp,rax
    1.00  movabs r9,0x3333333333333333           1.00  cmp r12,rbx
    1.00  and r8,r9                              1.00  jne L1
    1.00  movabs r9,0x3333333333333333              ·  mov rax,rbp
    1.00  and rdx,r9                                ·  pop rbx
    1.00  add rdx,r8                                ·  pop rbp
    1.00  mov r8,rdx                                ·  pop r12
    1.00  shr r8,0x4                                ·  ret
    1.00  add rdx,r8                                   cs nop WORD PTR [rax+rax*1+0x0]
    1.00  movabs r8,0xf0f0f0f0f0f0f0f        L2:
    1.00  and rdx,r8                                   xor ebp,ebp
    1.00  movabs r8,0x101010101010101                  pop rbx
    1.00  imul rdx,r8                                  mov rax,rbp
    1.00  shr rdx,0x38                                 pop rbp
    1.00  add rcx,rdx                                  pop r12
    1.00  cmp rax,rsi                                  ret
    1.00  jb L2                                        nop WORD PTR [rax+rax*1+0x0]
L3:                                             21.00  in __popcountdi2
       ·  mov rax,rcx
       ·  ret
a call starts here:
       ·  cld
       ·  jmp L1
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 25.03 for this machine code.
