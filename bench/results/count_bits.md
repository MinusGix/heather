# count_bits: an instruction that not every processor has

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

Each word is counted with masks and a multiplication, in place. gcc calls a function that does the same, since not every processor has `popcnt`. With that instruction it would take 1.2 cycles for a word. **This was written for older machine code, with 25.02 instructions.**

Cycles for one word: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 2,048 | 4.03 (3.57–4.03) | 4.67 (4.45–4.68) | 0.30 (0.29–0.31) | 2.19 (2.12–2.27) |
| 65,536 | 3.98 (3.96–4.02) | 4.55 (4.28–4.63) | 0.29 (0.27–0.29) | 2.20 (2.09–2.23) |
| 2,097,152 | 13.91 (12.05–15.96) | 15.63 (14.77–17.19) | 1.02 (0.99–1.03) | 3.14 (2.93–6.23) |
| instructions | 24.02 | 28.05 | 1.34 | 8.83 |
| bytes of code | 132 | 74 | 193 | 386 |

## Heather, `count_bits` is measured

```heather
// How many bits are set in a list of words.
import std::data::bitvec::count;
import std::data::list::sum;
import std::word;

fn count_bits(xs: List<u64>) → u64 {
    let mut total = 0;
    for x in xs {
        total := total + x.popcount();
    }
    total
}

// The answer is how many bits are set in all the words, if that fits in a word.
theorem count_bits_adds(xs: List<u64>, fits: Fits<u64>(xs.sum(BitVec::count_ones))): count_bits(xs).toNat() == xs.sum(BitVec::count_ones) {
    apply Loop::each_rule(count_bits::loop, Refl(), λ rest total => rest.sum(BitVec::count_ones) + total.toNat() == xs.sum(BitVec::count_ones), start = by omega);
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
       ·  mov eax,0x0                               ·  push r12
       ·  mov ecx,0x0                               ·  push rbp
       ·  cmp rax,rsi                               ·  push rbx
       ·  jae L2                                    ·  test rsi,rsi
L1:                                                 ·  je L2
    1.00  mov rdx,QWORD PTR [rdi+rax*8]             ·  mov rbx,rdi
    1.00  add rax,0x1                               ·  lea r12,[rdi+rsi*8]
    1.00  mov r8,rdx                                ·  xor ebp,ebp
    1.00  shr r8,1                                  ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  movabs r9,0x5555555555555555       L1:
    1.00  and r8,r9                              1.00  mov rdi,QWORD PTR [rbx]
    1.00  sub rdx,r8                             1.00  add rbx,0x8
    1.00  mov r8,rdx                             1.00  call <__popcountdi2>
    1.00  shr r8,0x2                             1.00  cdqe
    1.00  movabs r9,0x3333333333333333           1.00  add rbp,rax
    1.00  and r8,r9                              1.00  cmp r12,rbx
    1.00  and rdx,r9                             1.00  jne L1
    1.00  add rdx,r8                                ·  mov rax,rbp
    1.00  mov r8,rdx                                ·  pop rbx
    1.00  shr r8,0x4                                ·  pop rbp
    1.00  add rdx,r8                                ·  pop r12
    1.00  movabs r8,0xf0f0f0f0f0f0f0f               ·  ret
    1.00  and rdx,r8                                   cs nop WORD PTR [rax+rax*1+0x0]
    1.00  movabs r8,0x101010101010101        L2:
    1.00  imul rdx,r8                                  xor ebp,ebp
    1.00  shr rdx,0x38                                 pop rbx
    1.00  add rcx,rdx                                  mov rax,rbp
    1.00  cmp rax,rsi                                  pop rbp
    1.00  jb L1                                        pop r12
L2:                                                    ret
       ·  mov rax,rcx                                  nop WORD PTR [rax+rax*1+0x0]
       ·  ret                                   21.00  in __popcountdi2
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`instructions` in bench/programs.toml is 24.02 for this machine code.
