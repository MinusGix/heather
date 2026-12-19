---
title: Write matrix proofs once for any size
reviewed: 2026-12-17
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
Heather can already sum over a finite type, rename the indices and swap the order of two sums. Those are the main steps in the pencil-and-paper proof.

## Remaining
Make dimensions part of the types and check how much you have to spell out to use the result with rational and real numbers. Try it in the backwards pass of a linear layer.

## Resume
Build dot, matvec and transpose over Fin n. Use `lib/std/algebra/big_operator.hthr` and `lib/std/data/fintype.hthr` for the interchange law. Check a concrete 2 by 3 example.

## Handoff
See [[finite-linear-algebra]] and [[finite-sums-and-products]]. Keep the scalar assumptions as weak as the identity allows. Record any extra instance arguments a second caller needs.
