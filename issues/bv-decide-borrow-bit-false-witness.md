---
title: bv_decide: false counterexample on a bare borrow_sub_bit
status: open
labels: [bitvec,solver,tactics,bug]
area: tactics
created: 2026-12-05
updated: 2026-12-05
---

`bv_decide` refuses a Boolean tautology over `BitVec::borrow_sub_bit` and
names a counterexample that is not one:

```
fn sel(c: Bool, x, y: BitVec(64)) → BitVec(64) { match c { True => x, False => y } }

// Holds for every `c`; `bv_decide` answers
// "the claim is false at b = 9223372036854775808, a = 0".
theorem s2(a, b: BitVec(64)): sel(!b.borrow_sub_bit(a), b, a) = sel(b.borrow_sub_bit(a), a, b) { by bv_decide() }
// Also refused, same witness: `unsigned_lt_bit` is `borrow_sub_bit` by definition.
theorem s1(a, b: BitVec(64)): sel(b.unsigned_lt_bit(a), a, b) = sel(b.borrow_sub_bit(a), a, b) { by bv_decide() }
```

The same goal spelled with `unsigned_lt_bit` on both sides
(`sel(!b.unsigned_lt_bit(a), b, a) = sel(b.unsigned_lt_bit(a), a, b)`) is
proved. The trace says `at borrow_sub_bit(b, a): tried deciding a case of it:
failed as above`, so the case split on a bare `borrow_sub_bit` (which unfolds
to the ripple `borrow_next(head_bit(b), head_bit(a), …)`) appears to evaluate
the two sides at different readings of the bit; the witness `b = 2^63, a = 0`
is the one where reading the head bits as a signed comparison disagrees with
the unsigned borrow.

Not unsound (the kernel checks what `bv_decide` proves, and here it refuses),
but the counterexample is wrong, which is the diagnostic people trust most.
It bites x86 reasoning directly: `x86_64.hthr`'s `sub_flags` sets `cf :=
left.borrow_sub_bit(right)`, so every `cmp`/`jb`/`cmovae` proof meets the
bare bit. Found proving a lifted GCC `max_u64` against `if b < a { a } else
{ b }` (stage D3 of docs/native/verified-drop-in-equivalence-design.md),
where a two-arm `match h: b.borrow_sub_bit(a)` with `max_spec::True`/`False`
was the workaround.

Done when `s1`/`s2` above are proved (a probe in
`lib/_tests/std/tactic/`), or, if the bit is not read, refused without a
counterexample.
