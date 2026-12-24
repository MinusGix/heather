---
title: Write matrix proofs once for any size
reviewed: 2026-12-23
milestone: [math-finite, math-classes, ml-layers]
---
## Done when
You can multiply a matrix by a vector and prove that moving the matrix to the other side of a dot product transposes it. The same proof works for rectangular matrices and empty dimensions.

## Evidence
Heather can sum over a range, rename the indices (`lib/std/algebra/big_operator.hthr`) and swap the order of two sums (`range_swap` in the same file). Those are the main steps in the pencil-and-paper proof. Finite types with a count are in `lib/std/core/fintype.hthr`.

## Remaining
Make dimensions part of the types and check how much you have to spell out to use the result with rational and real numbers. Try it in the backwards pass of a linear layer.

## Resume
Build dot, matvec and transpose over `Fin n`. Use `range_swap` for the interchange law, and see whether its explicit relation and operation can be found by a class. Check a concrete 2 by 3 example.

## Handoff
See [[finite-linear-algebra]] and [[finite-sums-and-products]]. Keep the scalar assumptions as weak as the identity allows. Record any extra instance arguments a second caller needs.
