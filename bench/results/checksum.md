# checksum: what do the vector registers bring?

2026-12-24 16:35 UTC, commit e9e690d24 with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The sum again, written with `Lanes<u32, 16>`: 16 words in a round, in four vector registers, with a theorem that this is what the loop of `sum` gives. gcc and rustc have the plain loop. rustc takes 8 words in a round at `-O`, and gcc none at `-O2`.

Cycles for one word: the best round, and the worst in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 4,096 | 0.13 (0.13) | 1.00 (1.00) | 0.14 (0.15) | 0.16 (0.17) |
| 131,072 | 0.16 (0.17) | 0.98 (0.98) | 0.12 (0.13) | 0.16 (0.17) |
| 4,194,304 | 0.52 (0.52) | 1.08 (2.15) | 0.50 (0.52) | 0.50 (0.77) |
| instructions | 0.79 | 4.02 | 0.61 | 0.95 |
| bytes of code | 217 | 35 | 246 | 116 |

## Heather

```heather
// Add up a list of words, where the total is a word like them: sixteen of them in a round, in the vector registers.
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
fn checksum(xs: List<u32>) → u32 {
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

// Both add up the list.
fn sum(xs: List<u32>) → u32 { foldr(xs, λ a b => a + b, 0) }

theorem one_by_one_adds(xs: List<u32>): one_by_one(xs) == sum(xs) {
    chain(flip(BitVec::add_zero(one_by_one(xs))), Loop::each_rule(one_by_one::loop, Refl(), λ rest total => total + sum(rest) == sum(xs), λ x rest total before => chain(BitVec::add_assoc(total, x, sum(rest)), before), xs, 0, BitVec::zero_add(sum(xs))))
}

theorem checksum_adds(xs: List<u32>, fits: len(xs) < 2 ^ 64): checksum(xs) == sum(xs) {
    let laws: CommMonoid<u32>(λ a b => a + b) := BitVec::add_monoid;
    let left := CommMonoid::left(laws, xs);
    let together := λ(totals: Lanes<u32, 16>) => Lanes::together(λ a b => a + b, 0, totals);
    have rest: ∀ i: u64, ∀ total: u32, total + left(i.toNat()) == sum(xs) → (Loop::run(checksum::loop2(xs), (i, total))).snd == sum(xs) := λ i total start => {
        apply Loop::repeat_rule(checksum::loop2(xs), Refl(), λ s => s.snd + left(s.fst.toNat()) == sum(xs), λ s => s.snd == sum(xs), start = start);
        ?keeps := λ s more before => {
            have next: (s.fst + 1).toNat() == Succ(s.fst.toNat()) := by omega;
            rw(next);
            chain(CommMonoid::take_one(laws, xs, s.fst.toNat(), _, s.snd), before)
        };
        ?done := λ s over before => {
            have none: left(s.fst.toNat()) == 0 := CommMonoid::none_left(laws, xs, s.fst.toNat(), by omega);
            chain(flip(BitVec::add_zero(s.snd)), chain(cong_fn(BitVec::add(s.snd), flip(none)), before))
        };
    };
    apply Loop::repeat_rule(checksum::loop(xs), Refl(), λ s => together(s.fst) + left(s.snd.toNat()) == sum(xs), λ s => (Loop::run(checksum::loop2(xs), (s.snd, together(s.fst)))).snd == sum(xs));
    ?keeps := λ s more before => {
        have next: (s.snd + 16).toNat() == s.snd.toNat() + 16 := by omega;
        rw(next);
        chain(CommMonoid::take_lanes(laws, s.fst, xs, s.snd.toNat(), _), before)
    };
    ?done := λ s _ before => rest(s.snd, together(s.fst), before);
    ?start := chain(BitVec::zero_add(sum(drop(xs, 0))), cong_fn(sum, drop_zero(xs)));
}

theorem checksum_is_the_loop(xs: List<u32>, fits: len(xs) < 2 ^ 64): checksum(xs) == one_by_one(xs) { chain(checksum_adds(xs, fits), flip(one_by_one_adds(xs))) }
```

## C

```c
#include <stddef.h>
#include <stdint.h>

uint32_t checksum(const uint32_t *xs, size_t n) {
    uint32_t total = 0;
    for (size_t i = 0; i < n; i++) total += xs[i];
    return total;
}
```

## Machine code

In front of each instruction is how often it runs for one word. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
       ·  mov eax,0x10                                       ·  test rsi,rsi
       ·  cmp rax,rsi                                        ·  je L2
       ·  ja L3                                              ·  lea rdx,[rdi+rsi*4]
       ·  lea rax,[rsi-0x10]                                 ·  xor eax,eax
       ·  mov ecx,0x0                                        ·  nop DWORD PTR [rax+rax*1+0x0]
       ·  movq xmm0,rcx                               L1:
       ·  pshufd xmm0,xmm0,0x0                            1.00  add eax,DWORD PTR [rdi]
       ·  mov ecx,0x0                                     1.00  add rdi,0x4
       ·  movdqa xmm1,xmm0                                1.00  cmp rdi,rdx
       ·  movdqa xmm2,xmm0                                1.00  jne L1
       ·  movdqa xmm3,xmm0                                   ·  ret
       ·  cmp rcx,rax                                           nop DWORD PTR [rax+0x0]
       ·  ja L2                                       L2:
L1:                                                             xor eax,eax
    0.06  movdqu xmm4,XMMWORD PTR [rdi+rcx*4]                   ret
    0.06  movdqu xmm5,XMMWORD PTR [rdi+rcx*4+0x10]              cs nop WORD PTR [rax+rax*1+0x0]
    0.06  movdqu xmm6,XMMWORD PTR [rdi+rcx*4+0x20]              nop DWORD PTR [rax]
    0.06  movdqu xmm7,XMMWORD PTR [rdi+rcx*4+0x30]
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
          nop DWORD PTR [rax+0x0]
```

`instructions` in bench/programs.toml is 0.79 for this machine code.
