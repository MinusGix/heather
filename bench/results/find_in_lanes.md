# find_in_lanes: do the vector registers help with two ways out?

2026-12-24 22:27 UTC, commit 00578491a with changes  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

`find_byte` again, 64 bytes in a round, with a theorem that it is the plain loop. It is 10 to 14 times as fast as gcc and rustc, who have the plain loop: they make no vectors where a loop may stop early. It is also as fast as the `memchr` with AVX2 that is proved from its bytes (`lib/x86/Thread/Programs/MemchrAvx.hthr`), although it uses only what every processor has. That of the C library is about twice as fast while everything is in the cache. **This was written for older machine code, with 0.50 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.05 (0.05–0.05) | 1.01 (1.00–1.01) | 0.99 (0.78–1.01) | 1.01 (0.99–1.01) |
| 524,288 | 0.05 (0.05–0.05) | 1.00 (0.99–1.00) | 1.00 (0.66–1.07) | 0.99 (0.98–1.00) |
| 16,777,216 | 0.13 (0.13–0.13) | 2.00 (1.95–2.21) | 2.18 (1.98–2.42) | 2.03 (1.79–2.26) |
| instructions | 0.47 | 5.01 | 5.01 | 5.01 |
| bytes of code | 375 | 34 | 33 | 33 |

## Heather

```heather
// The first place of a byte, or `n`: 64 bytes in a round, in the vector registers. C calls it `memchr`.
import std::word;
import std::data::lanes;

// What it stands for.
fn one_by_one(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = 0;
    while i < n && xs[i] != c {
        i := i + 1;
    }
    i
}

// Which of the 64 bytes from place `i` on are `c`.
fn matches(xs: List<u8>, c: u8, i: Nat, there: i + 64 <= len(xs)) → Lanes<Bool, 64> { Lanes::each(λ x => x == c, Lanes::load(xs, i, 64, there)) }

// Goes over the blocks without `c`.
fn skip(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)) → u64 {
    let mut i: u64 = 0;
    while i.toNat() + 64 <= n.toNat() && ! Lanes::any(matches(xs, c, i.toNat(), by omega)) decreases n.toNat() - i.toNat() {
        i := i + 64;
    }
    i
}

// Then either the block at `i` has it, or fewer than 64 bytes are left.
fn find_in_lanes(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = skip(xs, n, c, fits);
    if there: i.toNat() + 64 <= n.toNat() {
        let found: u64 = Lanes::bits(matches(xs, c, i.toNat(), by omega));
        i + found.ctz()
    } else {
        while i < n && xs[i] != c {
            i := i + 1;
        }
        i
    }
}

// # It is the plain loop
// Both stop at the first `c`, and there is only one.
fn is(xs: List<u8>, m: Nat, c: u8, fits: m <= len(xs)) → (i: Nat) → i < m → Bool { λ i h => xs[i] == c }

fn Found(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs), i: u64) → Type { First(n.toNat(), is(xs, n.toNat(), c, fits), 0, i.toNat()) }

fn NotYet(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs), i: u64) → Type { NoneBefore(n.toNat(), is(xs, n.toNat(), c, fits), i.toNat()) }

theorem one_by_one_finds(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)): Found(xs, n, c, fits, one_by_one(xs, n, c, fits)) {
    Loop::search_finds(by omega, is(xs, n.toNat(), c, fits), λ _ _ _ => Refl(), Found(xs, n, c, fits), λ _ found => found, 0, NoneBefore::start)
}

theorem rest_finds(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs), i: u64, so_far: NotYet(xs, n, c, fits, i)): Found(xs, n, c, fits, Loop::run(find_in_lanes::loop(xs, n, c, fits), i)) {
    Loop::search_finds(by omega, is(xs, n.toNat(), c, fits), λ _ _ _ => Refl(), Found(xs, n, c, fits), λ _ found => found, i, so_far)
}

theorem gives(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)): Gives(64, n.toNat(), is(xs, n.toNat(), c, fits), λ i there => matches(xs, c, i, le_trans(_, _, _, there, fits))) { Gives::each(λ x => x == c, Gives::read(64, n.toNat(), xs)) }

theorem skips(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)):
    NotYet(xs, n, c, fits, skip(xs, n, c, fits)) ∧ (∀ there: (skip(xs, n, c, fits)).toNat() + 64 <= len(xs), (skip(xs, n, c, fits)).toNat() + 64 <= n.toNat() → Lanes::any(matches(xs, c, (skip(xs, n, c, fits)).toNat(), there)) = true)
{
    apply Loop::repeat_rule(skip::loop(xs, n, c, fits), Refl(), NotYet(xs, n, c, fits), λ i => NotYet(xs, n, c, fits, i) ∧ (∀ there: i.toNat() + 64 <= len(xs), i.toNat() + 64 <= n.toNat() → Lanes::any(matches(xs, c, i.toNat(), there)) = true), start = NoneBefore::start);
    ?keeps := λ i more so_far => {
        have there: i.toNat() + 64 <= n.toNat() := Condition::yes(Nat::le_decide(), Condition::also_left(_, _, more));
        have next: (i + 64).toNat() = i.toNat() + 64 := by omega;
        rw(next);
        NoneBefore::lanes(gives(xs, n, c, fits), so_far, there, data_flip_yes(_, Condition::also_right(_, _, more)))
    };
    ?done := λ i stop so_far => ⟨so_far, λ there inside => {
        have ⟨_, no⟩ := Condition::also_fails(_, _, stop, decide_bit_of(Nat::le_decide(), inside));
        data_flip_no(_, no)
    }⟩;
}

theorem find_in_lanes_finds(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)): Found(xs, n, c, fits, find_in_lanes(xs, n, c, fits)) {
    have ⟨so_far, some⟩ := skips(xs, n, c, fits);
    let i := skip(xs, n, c, fits);
    if there: i.toNat() + 64 <= n.toNat() {
        let block := matches(xs, c, i.toNat(), by omega);
        let lane := Lanes::first_lane(block, by omega, some(_, there), m := 64);
        have small: BitVec::trailing_zeros((Lanes::bits(block): u64)) < 64 := lane.there;
        have place: (i + BitVec::ctz((Lanes::bits(block): u64))).toNat() = i.toNat() + BitVec::trailing_zeros((Lanes::bits(block): u64)) := {
            have low: (BitVec::ctz((Lanes::bits(block): u64))).toNat() = BitVec::trailing_zeros((Lanes::bits(block): u64)) := BitVec::ctz_toNat(_);
            by omega
        };
        rw(place);
        NoneBefore::in_lanes(gives(xs, n, c, fits), so_far, there, lane)
    } else { rest_finds(xs, n, c, fits, i, so_far) }
}

theorem find_in_lanes_is_the_loop(xs: List<u8>, n: u64, c: u8, fits: n.toNat() <= len(xs)): find_in_lanes(xs, n, c, fits) == one_by_one(xs, n, c, fits) {
    BitVec::toNat_inj(_, _, First::unique(_, _, find_in_lanes_finds(xs, n, c, fits), one_by_one_finds(xs, n, c, fits)))
}
```

## C

```c
#include <stddef.h>
#include <stdint.h>

size_t find_in_lanes(const uint8_t *xs, size_t n, uint8_t c) {
    size_t i = 0;
    while (i < n && xs[i] != c) i++;
    return i;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
          int3                                               ·  mov rax,rsi
          int3                                               ·  xor ecx,ecx
          int3                                               ·  test rsi,rsi
          int3                                               ·  jne L2
          int3                                                  ret
L1:                                                             nop DWORD PTR [rax+rax*1+0x0]
       ·  cmp rdx,0x40                                L1:
       ·  jb L5                                           1.00  add rcx,0x1
       ·  lea rax,[rdx-0x40]                              1.00  cmp rax,rcx
       ·  movq xmm0,rcx                                   1.00  je L3
       ·  punpcklbw xmm0,xmm0                         L2:
       ·  punpcklwd xmm0,xmm0                             1.00  cmp BYTE PTR [rdi+rcx*1],dl
       ·  pshufd xmm0,xmm0,0x0                            1.00  jne L1
       ·  mov esi,0x0                                        ·  mov rax,rcx
       ·  cmp rsi,rax                                 L3:
       ·  ja L4                                              ·  ret
L2:                                                             cs nop WORD PTR [rax+rax*1+0x0]
    0.02  movdqu xmm1,XMMWORD PTR [rdi+rsi*1]                   nop DWORD PTR [rax+0x0]
    0.02  movdqu xmm2,XMMWORD PTR [rdi+rsi*1+0x10]
    0.02  movdqu xmm3,XMMWORD PTR [rdi+rsi*1+0x20]
    0.02  movdqu xmm4,XMMWORD PTR [rdi+rsi*1+0x30]
    0.02  pcmpeqb xmm1,xmm0
    0.02  pcmpeqb xmm2,xmm0
    0.02  pcmpeqb xmm3,xmm0
    0.02  pcmpeqb xmm4,xmm0
    0.02  por xmm1,xmm2
    0.02  por xmm1,xmm3
    0.02  por xmm1,xmm4
    0.02  pmovmskb r8d,xmm1
    0.02  cmp r8d,0x0
    0.02  jne L3
    0.01  add rsi,0x40
    0.01  cmp rsi,rax
    0.01  jbe L2
          jmp L4
L3:
       ·  mov rax,rsi
       ·  jmp L6
L4:
          mov rax,rsi
          jmp L6
L5:
          mov eax,0x0
L6:
       ·  lea rsi,[rdx-0x40]
       ·  mov r8d,0x0
       ·  cmp rdx,0x40
       ·  setae r8b
       ·  mov r9d,0x0
       ·  cmp rax,rsi
       ·  setbe r9b
       ·  and r8d,r9d
       ·  cmp r8b,0x0
       ·  je L7
       ·  movdqu xmm0,XMMWORD PTR [rdi+rax*1]
       ·  movdqu xmm1,XMMWORD PTR [rdi+rax*1+0x10]
       ·  movdqu xmm2,XMMWORD PTR [rdi+rax*1+0x20]
       ·  movdqu xmm3,XMMWORD PTR [rdi+rax*1+0x30]
       ·  movq xmm4,rcx
       ·  punpcklbw xmm4,xmm4
       ·  punpcklwd xmm4,xmm4
       ·  pshufd xmm4,xmm4,0x0
       ·  pcmpeqb xmm0,xmm4
       ·  pcmpeqb xmm1,xmm4
       ·  pcmpeqb xmm2,xmm4
       ·  pcmpeqb xmm3,xmm4
       ·  pmovmskb ecx,xmm0
       ·  pmovmskb edx,xmm1
       ·  shl rdx,0x10
       ·  or rcx,rdx
       ·  pmovmskb edx,xmm2
       ·  shl rdx,0x20
       ·  or rcx,rdx
       ·  pmovmskb edx,xmm3
       ·  shl rdx,0x30
       ·  or rcx,rdx
       ·  mov edx,0x40
       ·  bsf rdx,rcx
       ·  add rax,rdx
       ·  jmp L9
L7:
          cmp rax,rdx
          jae L9
L8:
          movzx esi,BYTE PTR [rdi+rax*1]
          cmp sil,cl
          je L9
          add rax,0x1
          cmp rax,rdx
          jb L8
L9:
       ·  ret
L10:
       ·  mov eax,0x0
       ·  cmp rdx,rsi
       ·  setbe al
       ·  ret
a call starts here:
       ·  call L10
       ·  cmp eax,0x0
       ·  jne L1
          ud2
          nop WORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 0.47 for this machine code.
