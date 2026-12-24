---
title: `rw` and `calc` run out of steps comparing 64-bit words that differ
status: closed
labels: [tactics,bitvec,performance]
area: tactics
created: 2026-12-21
updated: 2026-12-24
---

Found while proving `add rax, rcx` correct on Rattle's x86 model (`lib/x86`).

    fn widened(x: BitVec(64)) → BitVec(64) { BitVec::ofNat(BitVec::toNat(x)) }
    by rw(self(widened(a) + widened(b)), self(a), self(b))

runs out of steps, where `self` says `widened(x) == x`. The same proof for words of
any size `n` checks at once, and can then be used at 64.

`rw` compares its pattern with other parts of the goal. When two of those are words
that really differ, the comparison first tries their arguments and then unfolds both,
down to 64 separate bits with the unknown words inside. `calc` runs out in the same
way on a goal that mentions a whole processor state, even when its step has exactly
the type it needs. `chain(p, q)` from `std::core::loop` works there.

Ideas, cheapest first:

- In `rw`, look for the pattern as written before comparing by computation. Only
  compute if that finds nothing.
- In `calc`, compare each step's type as written first.
- Give one failed comparison a small budget of its own, so that it can't use up the
  whole declaration's.

Until then, state word lemmas for any `n` (`docs/proof-guide.md`).
`lib/x86/Examples/Add.hthr` is the real case.

## Log

- 2026-12-22: `by bv_decide` proves `BitVec::ofNat(toNat(a) + toNat(b)) == a + b` directly at 64 bits (`wrapped_sum` in `lib/std/tactic/bv/tests.hthr`), so the lemma for any `n` isn't needed for goals like this one. `rw` and `calc` themselves are unchanged.
- 2026-12-24: Closed: done. The example passes at 64 bits now. crates/k1-tactics/src/rw.rs; I ran the issue's example (widened(widened(a) + widened(b)) = a + b by rw with three rules, 64 bits) and it checks
