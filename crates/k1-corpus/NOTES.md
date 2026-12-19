# Writing programs against K1

Each file stands alone. The C0 example models the pure local/constant/binary
fragment of `lib/c0/c0_high.hthr` with total locals and unbounded naturals.
It proves constant folding correct for every environment and expression.
The stream laws concern finite observations only.

## Friction, highest cost first

1. **Impossible indexed arms still need a result.** Matching just `Cons`
   in `head` gave “missing arm Nil” even at `Succ(n)`. `Front` and `Rest`
   compute dummy Unit results at zero. Both matches need explicit motives.
   For `nth`, folding Fin into an accessor keeps the shrinking vector in
   the result type. A surface form for index refinement would help here.
2. **Recursive calls freeze other arguments.** An accumulator reverse
   calling itself on `t, Cons(x, ys)` failed the direct-child and unchanged
   parameters check. The simple reverse here repeatedly appends a singleton
   and takes quadratic time. A function-valued fold can thread changing
   state, as in the vector accessor.
3. **Rewriting is verbose.** Congruence, symmetry and transitivity require
   hand-written J motives. See the nested transports in `swap` and
   `optimize_sound`. Without imports, the independent files repeat helpers.
4. **Pair seeds need a type.** Inline `corec Stream (xs, ys)` gave “pair
   needs a Sigma annotation”. The typed `start` helper supplies it.
   The tail step can use a bare pair because its result type is known.

Formatting is checked for idempotence and byte-identical elaborated wire
output. The tests replay both versions, including the proofs, and compare
entry counts, signatures, universe arities and kinds. No axioms are allowed.
