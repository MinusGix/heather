# find_word: a search for a word, with vector registers and a comparison where they say yes

2026-12-25 02:33 UTC, commit ffca562f7  
Intel(R) Xeon(R) Processor @ 2.30GHz, family 6 model 167, 4 processors  
gcc (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0, rustc 1.97.0 (2d8144b78 2026-07-07)

The first place of a word in a text, with a theorem that it is the first one. At 64 places in a round the first and the last letter are compared, and all letters only where both are right. C has `memmem` of its library here, which is made for this and takes about twice as long. Rust compares at each place, as `windows` and `position` say. **This was written for older machine code, with 2.21 instructions.**

Cycles for one byte: the middle of four places for the code, and from the best to the worst place in brackets.

| size | Heather | gcc -O2 | gcc -O3 -march=native | rustc -O |
|--:|--:|--:|--:|--:|
| 16,384 | 0.16 (0.16–0.17) | 0.44 (0.44–0.45) | 0.44 (0.42–0.45) | 5.47 (5.35–6.50) |
| 524,288 | 0.15 (0.15–0.15) | 0.45 (0.43–0.45) | 0.45 (0.45–0.46) | 5.01 (4.97–5.05) |
| 16,777,216 | 0.21 (0.21–0.22) | 0.78 (0.55–1.03) | 0.62 (0.52–0.69) | 5.45 (5.30–6.03) |
| instructions | 3.30 | 2.06 | 2.06 | 25.87 |
| bytes of code | 1115 | 52 | 52 | 122 |

## Heather

```heather
// The first place of a word in a text, or `n`: 64 places in a round, in the vector registers. C calls it `memmem`.
// At each place the first and the last letter are compared, and the whole word only where both are right.
import std::word;
import std::data::lanes;

// Whether the word stands at place `i`.
fn stands(word, xs: List<u8>, m, i: u64, fits: m.toNat() <= len(word), there: i.toNat() + m.toNat() <= len(xs), small: i.toNat() + m.toNat() < 2 ^ 64) → Bool {
    let mut j = 0;
    while j < m && xs[i + j] == word[j] {
        j := j + 1;
    }
    j == m
}

// At which of the 64 places from `i` on both the first letter and the last one, `gap` further, are right.
fn may(xs: List<u8>, first, last: u8, i, gap: u64, there: i.toNat() + gap.toNat() + 64 <= len(xs), small: i.toNat() + gap.toNat() < 2 ^ 64) → Lanes<Bool, 64> {
    Lanes::both(λ(a, b: Bool) => a && b, Lanes::each(λ x => x == first, Lanes::load(xs, i.toNat(), 64, by omega)), Lanes::each(λ x => x == last, Lanes::load(xs, (i + gap).toNat(), 64, by omega)))
}

// Goes over the blocks in which no word starts.
fn skip(xs: List<u8>, n: u64, first, last: u8, gap, from: u64, fits: n.toNat() <= len(xs)) → u64 {
    let mut i = from;
    while i.toNat() + gap.toNat() + 64 <= n.toNat() && ! Lanes::any(may(xs, first, last, i, gap, by omega, by omega)) decreases n.toNat() - i.toNat() {
        i := i + 64;
    }
    i
}

// The next place where the word may stand, or one of the last 64.
fn next(xs: List<u8>, n: u64, first, last: u8, gap, from: u64, fits: n.toNat() <= len(xs)) → u64 {
    let i = skip(xs, n, first, last, gap, from, fits);
    if there: i.toNat() + gap.toNat() + 64 <= n.toNat() {
        let found: u64 = Lanes::bits(may(xs, first, last, i, gap, by omega, by omega));
        i + found.ctz()
    } else { i }
}

theorem skip_after(xs: List<u8>, n: u64, first, last: u8, gap, from: u64, fits: n.toNat() <= len(xs)): from.toNat() <= (skip(xs, n, first, last, gap, from, fits)).toNat() {
    rw(skip);
    apply Loop::repeat_rule(skip::loop(xs, n, first, last, gap, from, fits), Refl(), λ(i: u64) => from.toNat() <= i.toNat(), λ(i: u64) => from.toNat() <= i.toNat(), start = le_refl(_), done = λ i _ h => h);
    ?keeps := λ i more h => {
        have there: i.toNat() + gap.toNat() + 64 <= n.toNat() := Condition::yes(Nat::le_decide(), Condition::also_left(_, _, more));
        have on: (i + 64).toNat() = i.toNat() + 64 := by omega;
        rw(on);
        by omega
    };
}

theorem next_after(xs: List<u8>, n: u64, first, last: u8, gap, from: u64, fits: n.toNat() <= len(xs)): from.toNat() <= (next(xs, n, first, last, gap, from, fits)).toNat() {
    have before := skip_after(xs, n, first, last, gap, from, fits);
    let i := skip(xs, n, first, last, gap, from, fits);
    if there: i.toNat() + gap.toNat() + 64 <= n.toNat() {
        let found: u64 := Lanes::bits(may(xs, first, last, i, gap, by omega, by omega));
        have place := BitVec::ctz_toNat(found);
        have small := BitVec::trailing_zeros_le(_, found);
        have fits_word := BitVec::toNat_lt_pow(n);
        have sum: (i + found.ctz()).toNat() = i.toNat() + (found.ctz()).toNat() := by omega;
        rw(sum);
        by omega
    } else { before }
}

// The first place where the word stands, or `n`.
fn find_word(word, xs: List<u8>, m, n: u64, some: 0 < m.toNat(), all: m.toNat() <= len(word), fits: n.toNat() <= len(xs)) → u64 {
    let first = word[0];
    let last = word[m - 1];
    let mut i = next(xs, n, first, last, m - 1, 0, fits);
    while i.toNat() + m.toNat() <= n.toNat() && ! stands(word, xs, m, i, all, by omega, by omega) decreasing Succ(n.toNat()) - i.toNat() {
        have further := next_after(xs, n, first, last, m - 1, i + 1, fits);
        i := next(xs, n, first, last, m - 1, i + 1, fits);
    }
    if i.toNat() + m.toNat() <= n.toNat() { i } else { n }
}

// # It finds the first one
// The word stands at place `i`.
fn Stands(word, xs: List<u8>, m, i: ℕ) → Type { ∀ j: ℕ, j < m → nth(xs, i + j) = nth(word, j) }

// What a read of two bytes says about the two lists.
theorem same_there(xs, ys: List<u8>, i, j: ℕ, p: i < len(xs), q: j < len(ys)): xs[i] = ys[j] ↔ nth(xs, i) = nth(ys, j) {
    rw(at_nth(xs, i, p));
    rw(at_nth(ys, j, q));
    ⟨λ h => cong_fn(λ x => Some(x), h), λ h => Option::some_inj(_, _, h)⟩
}

theorem stands_right(word, xs: List<u8>, m, i: u64, fits: m.toNat() <= len(word), there: i.toNat() + m.toNat() <= len(xs), small: i.toNat() + m.toNat() < 2 ^ 64): stands(word, xs, m, i, fits, there, small) ↔ Stands(word, xs, m.toNat(), i.toNat()) {
    rw(stands);
    apply Loop::repeat_rule(stands::loop(word, xs, m, i, fits, there, small), Refl(), λ(j: u64) => j.toNat() <= m.toNat() ∧ Stands(word, xs, j.toNat(), i.toNat()), λ(j: u64) => BitVec::eq_bit(j, m) ↔ Stands(word, xs, m.toNat(), i.toNat()));
    ?start := ⟨by omega, λ j less => false_elim(by omega)⟩;
    ?keeps := λ j more so_far => {
        have less: j.toNat() < m.toNat() := le_of_leb(_, _, Condition::also_left(_, _, more));
        have same := (same_there(xs, word, (i + j).toNat(), j.toNat(), by omega, by omega)).mp(BitVec::eq_of_eq_bit(_, _, _, Condition::also_right(_, _, more)));
        have place: (i + j).toNat() = i.toNat() + j.toNat() := by omega;
        have on: (j + 1).toNat() = j.toNat() + 1 := by omega;
        rw(on);
        rw(place) in same;
        ⟨by omega, λ k inside => if early: k < j.toNat() { so_far.right(k, early) } else {
            have here: k = j.toNat() := by omega;
            rw(here);
            same
        }⟩
    };
    ?done := λ j stop so_far => {
        if less: j.toNat() < m.toNat() {
            have ⟨_, other⟩ := Condition::also_fails(_, _, stop, leb_true(_, _, less));
            have place: (i + j).toNat() = i.toNat() + j.toNat() := by omega;
            ⟨λ e => {
                have same: j = m := BitVec::eq_of_eq_bit(_, _, _, e);
                rw(same) in less;
                false_elim(by omega)
            }, λ all => {
                have here := all(j.toNat(), less);
                rw(place.symm) in here;
                false_elim(BitVec::ne_of_eq_bit(_, _, _, other)((same_there(_, _, _, _, _, _)).mpr(here)))
            }⟩
        } else {
            have same: j = m := BitVec::toNat_inj(_, _, by omega);
            rw(same);
            rw(same) in so_far;
            ⟨λ _ => so_far.right, λ _ => same_self(_)⟩
        }
    };
}

theorem letter({ word, xs: List<u8> }, { m, i: ℕ }, h: Stands(word, xs, m, i), j: ℕ, less: j < m, { place: ℕ }, same: place = i + j): nth(xs, place) = nth(word, j) {
    rw(same);
    h(j, less)
}

// `first` and `last` are the ends of the word, `gap` places apart.
struct Ends(word: List<u8>, m: ℕ, first, last: u8, gap: u64) {
    starts: nth(word, 0) = Some(first),
    stops: nth(word, gap.toNat()) = Some(last),
    apart: gap.toNat() + 1 = m
}

// Where the word stands, the lane says yes.
theorem yes_there({ word, xs: List<u8> }, { m: ℕ }, { first, last: u8 }, { i, gap: u64 }, { there: i.toNat() + gap.toNat() + 64 <= len(xs) }, { small: i.toNat() + gap.toNat() < 2 ^ 64 }, ends: Ends(word, m, first, last, gap), j: ℕ, less: j < 64, stands: Stands(word, xs, m, i.toNat() + j)):
    nth((may(xs, first, last, i, gap, there, small)).items, j) = Some(true)
{
    have wide := ends.apart;
    have place: (i + gap).toNat() = i.toNat() + gap.toNat() := by omega;
    have one: nth(xs, i.toNat() + j) = nth(word, 0) := letter(stands, 0, by omega, by omega);
    have two: nth(xs, (i + gap).toNat() + j) = nth(word, gap.toNat()) := letter(stands, gap.toNat(), by omega, by omega);
    have left: BitVec::eq_bit(first, first) = true := same_self(_);
    have right: BitVec::eq_bit(last, last) = true := same_self(_);
    have all: ∀ p: i.toNat() + 64 <= len(xs), ∀ q: (i + gap).toNat() + 64 <= len(xs),
        nth((Lanes::both(λ(a, b: Bool) => a && b, Lanes::each(λ x => x == first, Lanes::load(xs, i.toNat(), 64, p)), Lanes::each(λ x => x == last, Lanes::load(xs, (i + gap).toNat(), 64, q)))).items, j) = Some(true) := λ p q => {
            have start := (Lanes::nth_load(xs, i.toNat(), 64, p, j, less)).trans(one.trans(ends.starts));
            have stop := (Lanes::nth_load(xs, (i + gap).toNat(), 64, q, j, less)).trans(two.trans(ends.stops));
            have both := nth_pairwise(λ(a, b: Bool) => a && b, _, _, j, nth_map_some(_, λ x => x == first, j, _, start), nth_map_some(_, λ x => x == last, j, _, stop));
            rw(left, right) in both;
            both
        };
    all(by omega, by omega)
}

// So it stands nowhere in a block without a yes, and nowhere before the first yes.
theorem none_there({ word, xs: List<u8> }, { m: ℕ }, { first, last: u8 }, { i, gap: u64 }, { there: i.toNat() + gap.toNat() + 64 <= len(xs) }, { small: i.toNat() + gap.toNat() < 2 ^ 64 }, ends: Ends(word, m, first, last, gap), none: Lanes::any(may(xs, first, last, i, gap, there, small)) = false, j: ℕ, less: j < 64):
    ¬Stands(word, xs, m, i.toNat() + j)
{
    λ stands => impossible_tf(any_bit_refute(_, _, none, true, nth_mem(_, j, true, yes_there(there := there, small := small, ends, j, less, stands))))
}

theorem none_before({ word, xs: List<u8> }, { m: ℕ }, { first, last: u8 }, { i, gap: u64 }, { there: i.toNat() + gap.toNat() + 64 <= len(xs) }, { small: i.toNat() + gap.toNat() < 2 ^ 64 }, { t: ℕ }, ends: Ends(word, m, first, last, gap), yes: Lanes::FirstLane(64, may(xs, first, last, i, gap, there, small), t), j: ℕ, less: j < t):
    ¬Stands(word, xs, m, i.toNat() + j)
{
    have inside := yes.there;
    λ stands => impossible_ft(Option::some_inj(_, _, (yes.before(j, less)).symm.trans(yes_there(there := there, small := small, ends, j, by omega, stands))))
}

// No place where the word stands is jumped over.
theorem lowest_stays({ word, xs: List<u8> }, { m: ℕ }, { first, last: u8 }, { i, gap: u64 }, { there: i.toNat() + gap.toNat() + 64 <= len(xs) }, { small: i.toNat() + gap.toNat() < 2 ^ 64 }, ends: Ends(word, m, first, last, gap), k: ℕ, on: i.toNat() <= k, stands: Stands(word, xs, m, k)):
    i.toNat() + BitVec::trailing_zeros((Lanes::bits(may(xs, first, last, i, gap, there, small)): u64)) <= k
{
    let block := may(xs, first, last, i, gap, there, small);
    have most := BitVec::trailing_zeros_le(_, (Lanes::bits(block): u64));
    have place: k = i.toNat() + (k - i.toNat()) := by omega;
    rw(place) in stands;
    if some: Lanes::any(block) = true {
        have lowest := Lanes::first_lane(block, le_refl(64), some, m := 64);
        if over: i.toNat() + BitVec::trailing_zeros((Lanes::bits(block): u64)) <= k { over } else { false_elim(none_before(ends, lowest, k - i.toNat(), by omega)(stands)) }
    } else {
        have none := force_false(_, some);
        if over: i.toNat() + 64 <= k { by omega } else { false_elim(none_there(ends, none, k - i.toNat(), by omega)(stands)) }
    }
}

theorem skip_stays({ word: List<u8> }, xs: List<u8>, { m: ℕ }, n: u64, { first, last: u8 }, { gap: u64 }, from: u64, fits: n.toNat() <= len(xs), ends: Ends(word, m, first, last, gap), k: ℕ, on: from.toNat() <= k, stands: Stands(word, xs, m, k)):
    (skip(xs, n, first, last, gap, from, fits)).toNat() <= k
{
    rw(skip);
    apply Loop::repeat_rule(skip::loop(xs, n, first, last, gap, from, fits), Refl(), λ(i: u64) => i.toNat() <= k, λ(i: u64) => i.toNat() <= k, start = on, done = λ i _ h => h);
    ?keeps := λ i more so_far => {
        have there: i.toNat() + gap.toNat() + 64 <= n.toNat() := Condition::yes(Nat::le_decide(), Condition::also_left(_, _, more));
        have next: (i + 64).toNat() = i.toNat() + 64 := by omega;
        rw(next);
        if on: i.toNat() + 64 <= k { on } else {
            have place: k = i.toNat() + (k - i.toNat()) := by omega;
            rw(place) in stands;
            false_elim(none_there(ends, data_flip_yes(_, Condition::also_right(_, _, more)), k - i.toNat(), by omega)(stands))
        }
    };
}

theorem next_stays({ word: List<u8> }, xs: List<u8>, { m: ℕ }, n: u64, { first, last: u8 }, { gap: u64 }, from: u64, fits: n.toNat() <= len(xs), ends: Ends(word, m, first, last, gap), k: ℕ, on: from.toNat() <= k, stands: Stands(word, xs, m, k)):
    (next(xs, n, first, last, gap, from, fits)).toNat() <= k
{
    have so_far := skip_stays(xs, n, from, fits, ends, k, on, stands);
    let i := skip(xs, n, first, last, gap, from, fits);
    if there: i.toNat() + gap.toNat() + 64 <= n.toNat() {
        let found: u64 := Lanes::bits(may(xs, first, last, i, gap, by omega, by omega));
        have low: (found.ctz()).toNat() = found.trailing_zeros() := BitVec::ctz_toNat(found);
        have most := BitVec::trailing_zeros_le(_, found);
        have place: (i + found.ctz()).toNat() = i.toNat() + found.trailing_zeros() := by omega;
        rw(place);
        lowest_stays(ends, k, so_far, stands)
    } else { so_far }
}

// The word stands at place `i` and nowhere before it, or `i` is `n` and it stands nowhere.
struct FirstPlace(word, xs: List<u8>, m, n, i: ℕ) {
    before: ∀ k: ℕ, k + m <= n → Stands(word, xs, m, k) → i <= k,
    here: i = n ∨ Stands(word, xs, m, i)
}

theorem find_word_finds(word, xs: List<u8>, m, n: u64, some: 0 < m.toNat(), all: m.toNat() <= len(word), fits: n.toNat() <= len(xs)):
    FirstPlace(word, xs, m.toNat(), n.toNat(), (find_word(word, xs, m, n, some, all, fits)).toNat())
{
    have ends: Ends(word, m.toNat(), word[0], word[m - 1], m - 1) := Ends::mk(at_nth(word, 0, by omega), at_nth(word, _, by omega), by omega);
    rw(find_word);
    apply Loop::repeat_rule(find_word::loop(word, xs, m, n, some, all, fits), Refl(), λ(i: u64) => ∀ k: ℕ, Stands(word, xs, m.toNat(), k) → i.toNat() <= k, λ(i: u64) => FirstPlace(word, xs, m.toNat(), n.toNat(), (if i.toNat() + m.toNat() <= n.toNat() { i } else { n }).toNat()));
    ?start := λ k stands => next_stays(xs, n, 0, fits, ends, k, by omega, stands);
    ?keeps := λ i more so_far k here => {
        have there: i.toNat() + m.toNat() <= n.toNat() := Condition::yes(Nat::le_decide(), Condition::also_left(_, _, more));
        have not_yet := data_flip_yes(_, Condition::also_right(_, _, more));
        have so_far := so_far(k, here);
        have on: (i + 1).toNat() <= k := if same: i.toNat() = k {
            rw(same.symm) in here;
            impossible_tf(((stands_right(word, xs, m, i, _, _, _)).mpr(here)).symm.trans(not_yet))
        } else { by omega };
        next_stays(xs, n, i + 1, fits, ends, k, on, here)
    };
    ?done := λ i stop so_far => if there: i.toNat() + m.toNat() <= n.toNat() {
        have ⟨_, no⟩ := Condition::also_fails(_, _, stop, decide_bit_of(Nat::le_decide(), there));
        FirstPlace::mk(λ k _ here => so_far(k, here), Or::Inr((stands_right(word, xs, m, i, _, _, _)).mp(data_flip_no(_, no))))
    } else {
        FirstPlace::mk(λ k inside here => {
            have early := so_far(k, here);
            false_elim(by omega)
        }, Or::Inl(Refl()))
    };
}
```

## C

```c
#define _GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <string.h>

size_t find_word(const uint8_t *word, const uint8_t *xs, size_t m, size_t n) {
    const uint8_t *found = memmem(xs, n, word, m);
    return found ? (size_t)(found - xs) : n;
}
```

## Machine code

In front of each instruction is how often it runs for one byte. A dot stands for a few times in all, and nothing for never.

```
Heather                                               gcc -O2
L1:                                                          ·  push rbp
    0.06  lea rax,[rdx-0x40]                                 ·  mov rbp,rsi
    0.06  movq xmm0,rcx                                      ·  push rbx
    0.06  punpcklbw xmm0,xmm0                                ·  mov rbx,rcx
    0.06  punpcklwd xmm0,xmm0                                ·  mov rcx,rdx
    0.06  pshufd xmm0,xmm0,0x0                               ·  mov rdx,rdi
    0.06  movq xmm1,r8                                       ·  mov rsi,rbx
    0.06  punpcklbw xmm1,xmm1                                ·  mov rdi,rbp
    0.06  punpcklwd xmm1,xmm1                                ·  sub rsp,0x8
    0.06  pshufd xmm1,xmm1,0x0                               ·  call <__memmem>
    0.06  mov rsi,QWORD PTR [rsp+0x8]                        ·  mov rdx,rax
    0.06  cmp rdx,0x40                                       ·  sub rdx,rbp
    0.06  jb L6                                              ·  test rax,rax
L2:                                                          ·  mov rax,rbx
    0.07  cmp rsi,rax                                        ·  cmovne rax,rdx
    0.07  ja L5                                              ·  add rsp,0x8
    0.02  mov r10,rax                                        ·  pop rbx
    0.02  sub r10,rsi                                        ·  pop rbp
    0.02  cmp r9,r10                                         ·  ret
    0.02  ja L4                                                 cs nop WORD PTR [rax+rax*1+0x0]
    0.01  movdqu xmm2,XMMWORD PTR [rdi+rsi*1]                   xchg ax,ax
    0.01  movdqu xmm3,XMMWORD PTR [rdi+rsi*1+0x10]           ·  in .plt
    0.01  movdqu xmm4,XMMWORD PTR [rdi+rsi*1+0x20]        2.03  in __memmem
    0.01  movdqu xmm5,XMMWORD PTR [rdi+rsi*1+0x30]        0.01  in __memcmp_evex_movbe
    0.01  lea r10,[rsi+r9*1]
    0.01  movdqu xmm6,XMMWORD PTR [rdi+r10*1]
    0.01  movdqu xmm7,XMMWORD PTR [rdi+r10*1+0x10]
    0.01  movdqu xmm8,XMMWORD PTR [rdi+r10*1+0x20]
    0.01  movdqu xmm9,XMMWORD PTR [rdi+r10*1+0x30]
    0.01  pcmpeqb xmm2,xmm0
    0.01  pcmpeqb xmm3,xmm0
    0.01  pcmpeqb xmm4,xmm0
    0.01  pcmpeqb xmm5,xmm0
    0.01  pcmpeqb xmm6,xmm1
    0.01  pcmpeqb xmm7,xmm1
    0.01  pcmpeqb xmm8,xmm1
    0.01  pcmpeqb xmm9,xmm1
    0.01  pand xmm2,xmm6
    0.01  pand xmm3,xmm7
    0.01  pand xmm4,xmm8
    0.01  pand xmm5,xmm9
    0.01  por xmm2,xmm3
    0.01  por xmm2,xmm4
    0.01  por xmm2,xmm5
    0.01  pmovmskb r10d,xmm2
    0.01  cmp r10d,0x0
    0.01  jne L3
    0.01  add rsi,0x40
    0.01  cmp rdx,0x40
    0.01  jae L2
          jmp L6
L3:
          mov rax,rsi
          jmp L7
L4:
       ·  mov rax,rsi
       ·  jmp L7
L5:
    0.06  mov rax,rsi
    0.06  jmp L7
L6:
          mov rax,rsi
L7:
    0.06  cmp rdx,0x40
    0.06  jb L8
    0.06  sub rdx,0x40
    0.06  cmp rax,rdx
    0.06  ja L8
       ·  sub rdx,rax
       ·  cmp r9,rdx
       ·  ja L8
          movdqu xmm0,XMMWORD PTR [rdi+rax*1]
          movdqu xmm1,XMMWORD PTR [rdi+rax*1+0x10]
          movdqu xmm2,XMMWORD PTR [rdi+rax*1+0x20]
          movdqu xmm3,XMMWORD PTR [rdi+rax*1+0x30]
          add r9,rax
          movdqu xmm4,XMMWORD PTR [rdi+r9*1]
          movdqu xmm5,XMMWORD PTR [rdi+r9*1+0x10]
          movdqu xmm6,XMMWORD PTR [rdi+r9*1+0x20]
          movdqu xmm7,XMMWORD PTR [rdi+r9*1+0x30]
          movq xmm8,rcx
          punpcklbw xmm8,xmm8
          punpcklwd xmm8,xmm8
          pshufd xmm8,xmm8,0x0
          pcmpeqb xmm0,xmm8
          pcmpeqb xmm1,xmm8
          pcmpeqb xmm2,xmm8
          pcmpeqb xmm3,xmm8
          movq xmm8,r8
          punpcklbw xmm8,xmm8
          punpcklwd xmm8,xmm8
          pshufd xmm8,xmm8,0x0
          pcmpeqb xmm4,xmm8
          pcmpeqb xmm5,xmm8
          pcmpeqb xmm6,xmm8
          pcmpeqb xmm7,xmm8
          pand xmm0,xmm4
          pand xmm1,xmm5
          pand xmm2,xmm6
          pand xmm3,xmm7
          pmovmskb ecx,xmm0
          pmovmskb edx,xmm1
          shl rdx,0x10
          or rcx,rdx
          pmovmskb edx,xmm2
          shl rdx,0x20
          or rcx,rdx
          pmovmskb edx,xmm3
          shl rdx,0x30
          or rcx,rdx
          mov edx,0x40
          bsf rdx,rcx
          add rax,rdx
L8:
    0.06  ret
L9:
       ·  mov eax,0x0
       ·  cmp r8,rsi
       ·  setbe al
       ·  mov r10d,0x0
       ·  cmp r9,rcx
       ·  setbe r10b
       ·  and eax,r10d
       ·  mov r10d,0x0
       ·  cmp r8,0x0
       ·  seta r10b
       ·  and r10d,eax
       ·  mov rax,r10
       ·  ret
L10:
       ·  sub rsp,0x48
       ·  movzx eax,BYTE PTR [rdi]
       ·  lea rsi,[r8-0x1]
       ·  movzx r10d,BYTE PTR [rdi+rsi*1]
       ·  mov r11d,0x0
       ·  mov QWORD PTR [rsp],r11
       ·  mov QWORD PTR [rsp+0x8],r9
       ·  mov QWORD PTR [rsp+0x10],r8
       ·  mov QWORD PTR [rsp+0x18],rdx
       ·  mov QWORD PTR [rsp+0x20],rdi
       ·  mov QWORD PTR [rsp+0x28],rcx
       ·  mov QWORD PTR [rsp+0x30],rax
       ·  mov QWORD PTR [rsp+0x38],r10
       ·  mov QWORD PTR [rsp+0x40],rsi
       ·  mov rdi,rdx
       ·  mov rsi,rcx
       ·  mov rdx,r9
       ·  mov rcx,rax
       ·  mov r8,r10
       ·  mov r9,QWORD PTR [rsp+0x40]
       ·  call L1
       ·  mov r11,rax
       ·  mov r9,QWORD PTR [rsp+0x8]
       ·  mov r8,QWORD PTR [rsp+0x10]
       ·  mov rdx,QWORD PTR [rsp+0x18]
       ·  mov rdi,QWORD PTR [rsp+0x20]
       ·  mov rcx,QWORD PTR [rsp+0x28]
       ·  mov rax,QWORD PTR [rsp+0x30]
       ·  mov r10,QWORD PTR [rsp+0x38]
       ·  mov rsi,QWORD PTR [rsp+0x40]
       ·  mov QWORD PTR [rsp+0x8],rbx
       ·  mov QWORD PTR [rsp+0x10],rbp
       ·  mov QWORD PTR [rsp+0x18],r12
       ·  mov QWORD PTR [rsp+0x20],r13
       ·  mov QWORD PTR [rsp+0x28],r14
       ·  mov QWORD PTR [rsp+0x30],r15
       ·  mov QWORD PTR [rsp+0x38],r10
       ·  mov QWORD PTR [rsp+0x40],rsi
       ·  mov rbx,r9
       ·  mov rbp,r8
       ·  mov r12,rdx
       ·  mov r13,rdi
       ·  mov r14,rcx
       ·  mov r15,rax
       ·  cmp r11,rbx
       ·  ja L17
L11:
    0.06  mov rax,rbx
    0.06  sub rax,r11
    0.06  cmp rbp,rax
    0.06  ja L16
    0.06  mov eax,0x0
    0.06  cmp rax,rbp
    0.06  jae L14
L12:
    0.07  lea rcx,[r11+rax*1]
    0.07  movzx ecx,BYTE PTR [r12+rcx*1]
    0.07  movzx edx,BYTE PTR [r13+rax*1+0x0]
    0.07  cmp cl,dl
    0.07  jne L13
    0.01  add rax,0x1
    0.01  cmp rax,rbp
    0.01  jb L12
       ·  jmp L14
L13:
    0.06  add r11,0x1
    0.06  mov QWORD PTR [rsp],r11
    0.06  mov rdi,r12
    0.06  mov rsi,r14
    0.06  mov rdx,rbx
    0.06  mov rcx,r15
    0.06  mov r8,QWORD PTR [rsp+0x38]
    0.06  mov r9,QWORD PTR [rsp+0x40]
    0.06  call L1
    0.06  mov r11,rax
    0.06  cmp r11,rbx
    0.06  jbe L11
          jmp L17
L14:
       ·  cmp rax,rbp
       ·  je L15
          add r11,0x1
          mov QWORD PTR [rsp],r11
          mov rdi,r12
          mov rsi,r14
          mov rdx,rbx
          mov rcx,r15
          mov r8,QWORD PTR [rsp+0x38]
          mov r9,QWORD PTR [rsp+0x40]
          call L1
          mov r11,rax
          cmp r11,rbx
          jbe L11
          jmp L17
L15:
       ·  mov r9,rbx
       ·  mov rax,r11
       ·  mov r8,rbp
       ·  mov rbx,QWORD PTR [rsp+0x8]
       ·  mov rbp,QWORD PTR [rsp+0x10]
       ·  mov r12,QWORD PTR [rsp+0x18]
       ·  mov r13,QWORD PTR [rsp+0x20]
       ·  mov r14,QWORD PTR [rsp+0x28]
       ·  mov r15,QWORD PTR [rsp+0x30]
       ·  jmp L18
L16:
          mov r9,rbx
          mov rax,r11
          mov r8,rbp
          mov rbx,QWORD PTR [rsp+0x8]
          mov rbp,QWORD PTR [rsp+0x10]
          mov r12,QWORD PTR [rsp+0x18]
          mov r13,QWORD PTR [rsp+0x20]
          mov r14,QWORD PTR [rsp+0x28]
          mov r15,QWORD PTR [rsp+0x30]
          jmp L18
L17:
          mov r9,rbx
          mov rax,r11
          mov r8,rbp
          mov rbx,QWORD PTR [rsp+0x8]
          mov rbp,QWORD PTR [rsp+0x10]
          mov r12,QWORD PTR [rsp+0x18]
          mov r13,QWORD PTR [rsp+0x20]
          mov r14,QWORD PTR [rsp+0x28]
          mov r15,QWORD PTR [rsp+0x30]
L18:
       ·  mov rcx,r9
       ·  sub rcx,rax
       ·  mov edx,0x0
       ·  cmp rax,r9
       ·  setbe dl
       ·  mov esi,0x0
       ·  cmp r8,rcx
       ·  setbe sil
       ·  and edx,esi
       ·  cmp dl,0x0
       ·  cmovne r9,rax
       ·  mov rax,r9
       ·  add rsp,0x48
       ·  ret
a call starts here:
       ·  call L9
       ·  cmp eax,0x0
       ·  jne L10
          ud2
          nop DWORD PTR [rax+rax*1+0x0]
```

`instructions` in bench/programs.toml is 3.30 for this machine code.
