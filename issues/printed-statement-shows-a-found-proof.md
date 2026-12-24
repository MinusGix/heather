---
title: A printed statement shows the proof that a default argument found
status: open
labels: [bug,elaborator,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`crates/k1-modules/tests/read_back.rs` prints every statement and elaborates the text again. This one couldn't be read back:

```heather
theorem four_rounds_is(p: Sha2, state: Sha2Halves(width(p)), x: Lanes<BitVec(width(p)), 4>):
    (four_rounds(p, state, x)).state() = round_with(p, … round_with(p, state.state(), x.lane(0)) …, x.lane(3))
```

`x.lane(0)` has a third argument, `less: j < n := by omega`, that nobody writes. The text shows the proof that `omega` found, with names that only the kernel has:

    Lanes::lane(z, 0, #557(4, Succ(0), |h| #556(3 + Succ(0), #554(…))))

So a message about such a statement would show that too. While a proof is being written, the goal has `Lanes::lane(x, 0, ?2)`, which isn't what one wrote either.

**What I did.** The four rounds have a name of their own now, `four_single_rounds` in [sha2_lanes.hthr](../lib/std/crypto/sha2_lanes.hthr), so the statement has no such proof in it.

**Done when** an argument with a default is left out of the text when the default finds it again, and a statement with `x.lane(0)` reads back.

[[import-fails-if-a-statement-has-a-found-proof]] is about the same statements.

## Log

- 2026-12-24: `A.at(0, 3)` for a matrix is such a statement too: `std_reads_back` failed for two examples in `lib/std/linear/matrix.hthr`, which now show the whole table with `A.rows` instead. With `Operator::Index` this doesn't happen, since `get` can leave the proof out of the term: `x[2]` for a vector is `x.entry(2, 0)`.
- 2026-12-24: Two more statements in `lib/std/linear/solve.hthr` failed in `std_reads_back`. One had `A.at(i, 0)` and now has `A.entry(i, 0)`. The other had `Matrix::of([[8 / 7], [11 / 7]])`, whose proof that the rows are equally long came back about another type. `Vector::of([8 / 7, 11 / 7])` needs no proof and is easier to read.

[[printed-statement-leaves-out-a-type]] is the other statement that does not read back.
