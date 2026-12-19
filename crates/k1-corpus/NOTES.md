# Writing programs against K1

Each file stands alone. The C0 example models the pure local/constant/binary
fragment of `lib/c0/c0_high.hthr` with total locals and unbounded naturals.
It proves constant folding correct for every environment and expression.
The stream laws concern finite observations only.

## Friction, highest cost first

1. **No public declaration stream for replay.** `Module::env()` exposes
   checked entries. Opaque proofs have lost their bodies and families have
   expanded into several entries. The test reconstructs single-family blocks
   and re-elaborates each prefix with only its final theorem changed to a
   function. It restores opacity for replay. This repeats work quadratically
   and depends on entry layout. A callback carrying each accepted `Decl`
   would remove most of the harness.
2. **Unsolved arguments leak kernel IDs.** In `instances`, replacing the
   body of `nat_law` by `Law(|x: Nat| Refl())` gave `K1 Unknown(4294967293)`
   at `Refl()`. Giving all three parameters via `@Law` works. Dropping
   `z=nat_zero` in `alternate` gave `K1 Unknown(4294967295)`. Report which
   dictionary or constructor slot still needs a value.
3. **Eager instance selection depends on argument order.** In
   `nat_identity`, `plus(zero(), n)` chose the newer Flag default before
   seeing `n` and reported “expected Flag, found Nat”. Naming `A=Nat`
   fixes it. Delay search until later arguments constrain the carrier.
   The secondary index keys on the first class argument. `selected` and
   `alternate` also distinguish operations inside the same Nat bucket.
4. **Impossible indexed arms still need a result.** Matching just `Cons`
   in `head` gave “missing arm Nil” even at `Succ(n)`. `Front` and `Rest`
   compute dummy Unit results at zero. Both matches need explicit motives.
   For `nth`, folding Fin into an accessor keeps the shrinking vector in
   the result type. A surface form for index refinement would help here.
5. **Recursive calls freeze other arguments.** An accumulator reverse
   calling itself on `t, Cons(x, ys)` failed the direct-child and unchanged
   parameters check. The simple reverse here repeatedly appends a singleton
   and takes quadratic time. A function-valued fold can thread changing
   state, as in the vector accessor.
6. **Rewriting is verbose.** Congruence, symmetry and transitivity require
   hand-written J motives. See the nested transports in `swap` and
   `optimize_sound`. Without imports, the independent files repeat helpers.
7. **Pair seeds need a type.** Inline `corec Stream (xs, ys)` gave “pair
   needs a Sigma annotation”. The typed `start` helper supplies it.
   The tail step can use a bare pair because its result type is known.

Formatting is checked for idempotence and byte-identical elaborated wire
output. The tests replay both versions, including the proofs, and compare
entry counts, signatures, universe arities and kinds. No axioms are allowed.
