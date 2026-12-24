# checksum_by_hand: does the library's loop cost anything?

2026-12-24 18:56 UTC, commit e8548f9bb  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

No. This is `checksum` with its two loops written in the program, and the code of the loops is the same. `checksum` only has a precondition more, [which is tested and always holds](../../issues/native-precondition-that-always-holds.md).

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.13 (0.13) | 1.00 (1.00) | 0.14 (0.15) | 0.17 (0.17) |
| 131,072 | 0.16 (0.18) | 0.98 (1.02) | 0.12 (0.13) | 0.17 (0.18) |
| 4,194,304 | 0.51 (0.75) | 1.09 (2.58) | 0.49 (0.51) | 0.54 (0.58) |
| instructions | 0.79 | 4.02 | 0.61 | 0.95 |
| bytes of code | 213 | 35 | 246 | 116 |

## Heather

```heather
// `checksum` again, with its two loops written here and not taken from the library.
import std::word;
import std::data::lanes;

// What it stands for.
fn one_by_one(xs: List<u32>) → u32 {
    let mut total = 0;
    for x in xs {
        total := total + x;
    }
    total
}

// Sixteen totals side by side, and then what is left one by one.
fn checksum_by_hand(xs: List<u32>) → u32 {
    let n: u64 = BitVec::ofNat(len(xs));
    let mut totals: Lanes<u32, 16> = Lanes::all(16, 0);
    let mut i: u64 = 0;
    while i.toNat() + 16 <= n.toNat() {
        totals := Lanes::both(λ a b => a + b, totals, Lanes::load(xs, i.toNat(), 16, by omega));
        i := i + 16;
    }
    let mut total = Lanes::together(λ a b => a + b, 0, totals);
    while i < n {
        total := total + xs[i];
        i := i + 1;
    }
    total
}

// # It is the plain loop
// Both add up the list. What is there so far, with what is left, is always all of it.
theorem one_by_one_adds(xs: List<u32>): one_by_one(xs) = ∑ x ∈ xs, x {
    Loop::keeps(one_by_one::loop, λ done total => total = ∑ x ∈ done, x, (xs, 0), Q = λ total => total = ∑ x ∈ xs, x, round = λ done x total so_far => {
        rw(so_far);
        flip(List::sum_last<u32>(done, x))
    })
}

// workaround: [[inferred-word-type-is-a-type-mismatch]]. That is why the facts about sums say `<u32>`.
theorem checksum_by_hand_adds(xs: List<u32>, fits: Fits<u64>(len(xs))): checksum_by_hand(xs) = ∑ x ∈ xs, x {
    let all := ∑ x ∈ xs, x;
    let left := λ(i: u64) => ∑ x ∈ drop(xs, i.toNat()), x;

    // while i + 16 <= n
    have by_sixteen := Loop::keeps(checksum_by_hand::loop(xs), λ now => now.fst.sum() + left(now.snd) = all, (Lanes::all(16, 0), 0), Q = λ now => now.fst.sum() + left(now.snd) = all,
        start = Lanes::sum_start<u32>(),
        round = λ now more so_far => {
            have step: (now.snd + 16).toNat() = now.snd.toNat() + 16 := by omega;
            Lanes::sum_next<u32>(so_far, step)
        });

    // while i < n
    Loop::keeps(checksum_by_hand::loop2(xs), λ now => now.snd + left(now.fst) = all, _, Q = λ end => end.snd = all,
        start = by_sixteen,
        round = λ now more so_far => {
            have step: (now.fst + 1).toNat() = now.fst.toNat() + 1 := by omega;
            List::sum_next<u32>(so_far, step)
        },
        end = λ now over so_far => List::sum_end<u32>(so_far))
}

theorem checksum_by_hand_is_the_loop(xs: List<u32>, fits: Fits<u64>(len(xs))): checksum_by_hand(xs) = one_by_one(xs) { chain(checksum_by_hand_adds(xs, fits), flip(one_by_one_adds(xs))) }
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint32_t checksum_by_hand(const uint32_t *xs, size_t n) {
    uint32_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
       ·  cmp rsi,0x10                                       ·  test rsi,rsi
       ·  jb L3                                              ·  je L2
       ·  lea rax,[rsi-0x10]                                 ·  lea rdx,[rdi+rsi*4]
       ·  mov ecx,0x0                                        ·  xor eax,eax
       ·  movq xmm0,rcx                                      ·  nop DWORD PTR [rax+rax*1+0x0]
       ·  pshufd xmm0,xmm0,0x0                        L1:
       ·  mov ecx,0x0                                     1.00  add eax,DWORD PTR [rdi]
       ·  movdqa xmm1,xmm0                                1.00  add rdi,0x4
       ·  movdqa xmm2,xmm0                                1.00  cmp rdi,rdx
       ·  movdqa xmm3,xmm0                                1.00  jne L1
       ·  cmp rcx,rax                                        ·  ret
       ·  ja L2                                                 nop DWORD PTR [rax+0x0]
L1:                                                   L2:
    0.06  movdqu xmm4,XMMWORD PTR [rdi+rcx*4]                   xor eax,eax
    0.06  movdqu xmm5,XMMWORD PTR [rdi+rcx*4+0x10]              ret
    0.06  movdqu xmm6,XMMWORD PTR [rdi+rcx*4+0x20]              cs nop WORD PTR [rax+rax*1+0x0]
    0.06  movdqu xmm7,XMMWORD PTR [rdi+rcx*4+0x30]              nop DWORD PTR [rax]
    0.06  paddd xmm0,xmm4
    0.06  paddd xmm2,xmm5
    0.06  paddd xmm1,xmm6
    0.06  paddd xmm3,xmm7
    0.06  add rcx,0x10
    0.06  cmp rcx,rax
    0.06  jbe L1
L2:
       ·  mov rax,rcx
       ·  jmp L4
L3:
          mov eax,0x0
          movq xmm0,rax
          pshufd xmm0,xmm0,0x0
          mov eax,0x0
          movdqa xmm1,xmm0
          movdqa xmm2,xmm0
          movdqa xmm3,xmm0
L4:
       ·  paddd xmm0,xmm1
       ·  paddd xmm2,xmm3
       ·  paddd xmm0,xmm2
       ·  pshufd xmm1,xmm0,0xee
       ·  paddd xmm0,xmm1
       ·  pshufd xmm1,xmm0,0x55
       ·  paddd xmm0,xmm1
       ·  movq rcx,xmm0
       ·  cmp rax,rsi
       ·  jae L6
L5:
          mov edx,DWORD PTR [rdi+rax*4]
          add rax,0x1
          add ecx,edx
          cmp rax,rsi
          jb L5
L6:
       ·  mov rax,rcx
       ·  ret
          cs nop WORD PTR [rax+rax*1+0x0]
          nop
```

`instructions` in bench/programs.toml is 0.79 for this machine code.
