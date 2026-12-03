---
title: owned fn: an if on a proposition about an I/O count sees the call's pure answer
status: closed
labels: [ownership,io,elaboration]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

In an `owned fn`, an `if` on a proposition about an I/O count (`if k = 0`
where `let k = io::read(&mut w, …)`) elaborates to `decide_bit<P>()`, and
`P` reaches the reflector with the call reduced to its pure answer: the
committed world does not withhold `io::read`'s body
(docs/language/interface-definitions-design.md §11). Without care, the
program would compile the pure reading's `0`, a silently wrong program.

Today: `io::read` and `io::write` answer `io::answer(w)`, a `match` on the
world, never a literal; the reflector refuses a call to `io::answer` with
a message pointing at `Bool` tests (`k.eq_bit(0)`, `n.unsigned_lt_bit(k)`),
and lib/_tests/lang/ownership/io_tests.hthr's `empty_by_prop` asserts the
refusal. Declaring the io functions `interface fn` was tried: the
reflector then saw the call, but the generated `decreases` obligations of
a loop that tests `k` broke (the elaborator saw through the interface
definition, the kernel gate did not).

Wanted: `if k = 0` on an I/O count compiles. Either the reflector reads
`decide_bit<P>()` from the proposition as written (before δ-reduction of
`k`'s call), or the io calls are opaque to the condition's elaboration
while staying transparent to measure proofs.

## Log

- 2026-12-03: -
