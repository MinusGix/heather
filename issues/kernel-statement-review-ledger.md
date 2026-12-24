---
title: Show the exact statement that the kernel checked
status: open
labels: [kernel,metatheory,design,tooling]
area: kernel
created: 2026-12-17
updated: 2026-12-24
milestone: [none]
---

A person who wants to trust a theorem has to know what the kernel was given as its statement. Nothing shows that. `docs/trust-base.md` lists it as a known gap ("Nothing shows you the exact statement the kernel checked").

The source isn't enough. Notation, implicit arguments, instances and coercions stand between it and the kernel's term, and a statement with a wrong instance can look right.

## Wanted

1. **A command that prints the statement of a named theorem as the kernel has it**: all arguments, all instances, and the definitions that it uses, each with its module. Beside it, the axioms it rests on. `--deny-axioms` reads the source today. This should come from the checked declarations.
2. **The printer defines the format.** What `heather replay` reads should be what the printer writes, and reading back a printed statement should give the same term. Rocq4All proves this about its format (`docs/surveys/rocq4all-survey.md` §3.7).
3. **One short file of trusted statements** that a person can read in a sitting: the rules of K1, the theorems of `lean/k1` that we quote, and each theorem that we advertise. It changes only after a review, and it marks what has changed since the last one. The proofs may be written by anyone, the statements belong to Minus.

`docs/kernel/type-theory-ledger.md` was meant as part of this. It describes the previous kernel, with code layers that K1 doesn't have. Write it again for K1 or move it to `docs/archive/`.

## Done when

Point 1 works for a theorem that uses `+` through a class instance, and the file of point 3 exists.

The text before the move to K1: `git show legacy-final-2026-12:issues/kernel-statement-review-ledger.md`.
