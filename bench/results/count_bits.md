# count_bits: an instruction that not every processor has

2026-12-24 01:54 UTC, commit 493f883f5  
Intel(R) Xeon(R) Processor @ 2.10GHz, family 6 model 207, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The compiler refuses `popcount`, so the bits are counted with masks and a multiplication, in two loops. The instruction `popcnt` would take 1.2 cycles for a word.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 2,048 | 8.17 (8.85) | 4.43 (4.86) | 0.30 (0.30) | 2.01 (2.04) |
| 65,536 | 8.12 (8.81) | 4.32 (4.58) | 0.28 (0.38) | 2.00 (2.19) |
| 2,097,152 | 8.79 (8.94) | 5.82 (5.99) | 0.73 (0.80) | 2.09 (2.39) |
| instructions | 56.04 | 28.05 | 1.34 | 8.83 |
| bytes of code | 292 | 74 | 193 | 386 |

The compiler refuses `count_bits`:

```
it counts bits
```

## Heather, `count_bits_by_hand` is measured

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
       ·  mov rax,0x0                               ·  push r12
       ·  mov rcx,0x0                               ·  push rbp
L1:                                                 ·  push rbx
    1.00  cmp rax,rsi                               ·  test rsi,rsi
    1.00  jae L2                                    ·  je L2
    1.00  mov rdx,rax                               ·  mov rbx,rdi
    1.00  add rdx,0x1                               ·  lea r12,[rdi+rsi*8]
    1.00  mov rax,QWORD PTR [rdi+rax*8]             ·  xor ebp,ebp
    1.00  mov r8,rax                                ·  nop WORD PTR [rax+rax*1+0x0]
    1.00  shr r8,1                           L1:
    1.00  movabs r9,0x5555555555555555           1.00  mov rdi,QWORD PTR [rbx]
    1.00  and r8,r9                              1.00  add rbx,0x8
    1.00  sub rax,r8                             1.00  call 402130 <__popcountdi2>
    1.00  movabs r8,0x3333333333333333           1.00  cdqe
    1.00  mov r9,rax                             1.00  add rbp,rax
    1.00  and r9,r8                              1.00  cmp r12,rbx
    1.00  shr rax,0x2                            1.00  jne L1
    1.00  movabs r8,0x3333333333333333              ·  mov rax,rbp
    1.00  and rax,r8                                ·  pop rbx
    1.00  add r9,rax                                ·  pop rbp
    1.00  mov rax,r9                                ·  pop r12
    1.00  shr rax,0x4                               ·  ret
    1.00  add r9,rax                                   cs nop WORD PTR [rax+rax*1+0x0]
    1.00  movabs rax,0xf0f0f0f0f0f0f0f       L2:
    1.00  and r9,rax                                   xor ebp,ebp
    1.00  movabs rax,0x101010101010101                 pop rbx
    1.00  imul r9,rax                                  mov rax,rbp
    1.00  shr r9,0x38                                  pop rbp
    1.00  add rcx,r9                                   pop r12
    1.00  mov rax,rdx                                  ret
    1.00  jmp L1                                       nop WORD PTR [rax+rax*1+0x0]
L2:                                             21.00  in __popcountdi2
       ·  mov rax,0x0
       ·  mov rcx,0x0
L3:
    1.00  cmp rax,rsi
    1.00  jae L4
    1.00  mov rdx,rax
    1.00  add rdx,0x1
    1.00  mov rax,QWORD PTR [rdi+rax*8]
    1.00  mov r8,rax
    1.00  shr r8,1
    1.00  movabs r9,0x5555555555555555
    1.00  and r8,r9
    1.00  sub rax,r8
    1.00  movabs r8,0x3333333333333333
    1.00  mov r9,rax
    1.00  and r9,r8
    1.00  shr rax,0x2
    1.00  movabs r8,0x3333333333333333
    1.00  and rax,r8
    1.00  add r9,rax
    1.00  mov rax,r9
    1.00  shr rax,0x4
    1.00  add r9,rax
    1.00  movabs rax,0xf0f0f0f0f0f0f0f
    1.00  and r9,rax
    1.00  movabs rax,0x101010101010101
    1.00  imul r9,rax
    1.00  shr r9,0x38
    1.00  add rcx,r9
    1.00  mov rax,rdx
    1.00  jmp L3
L4:
       ·  mov rax,rcx
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          xchg ax,ax
```

`code` in bench/programs.toml is `9493bd71d0edb345` for this machine code.
