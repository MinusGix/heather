# Writing programs against K1

Each file stands alone. The C0 example models the pure local/constant/binary
fragment of `lib/c0/c0_high.hthr` with total locals and unbounded naturals.
It proves constant folding correct for every environment and expression.
The stream laws concern finite observations only.

## Resolved in the corpus

- **Impossible arms.** `head` and `tail` match only `Cons`. For a single Nat
  index, the inferred motive splits zero from successor, returning Unit on
  the impossible side. An omitted constructor must reduce to the opposite
  index constructor. An unknown index still requires coverage.
- **Linear reverse.** `rev_acc` builds one cons cell per step. The inferred
  motive quantifies over the accumulator. The proof `length_rev_acc` changes
  the accumulator too, and `length_rev` specializes it to Nil.
- **Pair seeds.** `zipWith` starts from `corec Stream (xs, ys)`. When both
  component types can be inferred the seed gets a nondependent Sigma.
  Checking a pair against a supplied Sigma still supports dependency.
- **Rewriting.** `swap` and `distrib_right` use specialized equalities to
  orient commutativity without looping. `length_reverse_twice` reuses
  one universe-polymorphic rule at two different arguments.

## Remaining friction

- **Index refinement.** Multiple indices, deeper clashes and indices other
  than Nat still need explicit motives or total branches. For `nth`, folding
  Fin into an accessor keeps the shrinking vector in the result type.
- **Recursive arguments.** Automatic generalization covers independent
  explicit parameters in Nat and first-order, unindexed, nonmutual folds.
  Dependent parameter telescopes and more general recursion still need
  explicit function-valued motives.

Formatting is checked for idempotence and byte-identical elaborated wire
output. The tests replay both versions, including the proofs, and compare
entry counts, signatures, universe arities and kinds. No axioms are allowed.
