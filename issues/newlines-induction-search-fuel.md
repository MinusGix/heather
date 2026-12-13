---
title: Bound arithmetic search in the README newline-counting loop
status: closed
labels: [tactics,bitvec,omega,proofs]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-12
updated: 2026-12-12
---

`examples/readme/lines.hthr` fails at `List::newlines_at_most` on the T10
baseline `d97719583`. I reproduced this on an unmodified archive of that
commit as well as during the SwissTable loop work. The PR lane reports
`readme_examples_check`. The later unbound name is a consequence.

Run `heather check --cache --kernel-workers 1 examples/readme/lines.hthr`.
The proof `induct List::newlines(span, length, i, count); all_goals { bv_omega }`
reports that search fuel was exhausted. Explicitly adding the
`toNat_sub(64, length, i, started)` equation in all arms did not resolve it.

This is a small regression case for bounded loop reasoning. Each recursive
step advances by one byte and increments the count by either zero or one.
The hypotheses already bound the total by the initial count plus the
remaining length and exclude overflow. Identify the first expensive
arithmetic obligation and keep the existing theorem and one-line proof
checking within the normal budget. See [[word-guard-proof-gaps]] and
`docs/tactics/algorithm-proofs.md`.

## Log

- 2026-12-12: The unchanged-count recursive arm exhausted fuel when transferring the induction
  bound to `count + (length - i)`. CutSat discarded a full bound on the modular
  difference while looking for a tighter sum of smaller inequalities. Exact
  divisibility now keeps that bound when it matches the target including its
  constant. For a word sum `r`, this lets `0 <= x+y-r` combine with
  `x+y < 2^w` and `0 <= r` to show the multiple of `2^w` is zero.
  The original one-line proof checks with unchanged fuel and `--deny-axioms`.
  `skip_count_bound` in `lib/_tests/std/tactic/bitvec_omega_tests.hthr` isolates
  the failing arm. Both the CutSat and bitvector tactic tests pass.
