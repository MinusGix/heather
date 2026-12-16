---
title: bytes_level_from_function_ir: a loop's bound-zero copies keep every width, FunctionIR's outputs only the word
status: closed
labels: [native,bytes-level]
area: heather-in-heather
created: 2026-12-06
updated: 2026-12-15
---

Found while stating the loop case of `translated_runs_as_old`
([[bytes-level-translation]], item 3's entry 1).

Where the path does not know a loop's bound is a nonzero constant,
`bounded_loop` (lib/native/bytes_level/bytes_level_from_function_ir.hthr)
emits the bound-zero branch: `copies(s, inputs, outputs, t)`, one
`Compute(Move(64, o, i))` per word element. A `Move` copies every width
of its source (`Node::value`: `λ w => values(w, source)`). FunctionIR's
loop binds its outputs with `Valuation::bind`, which sets `word_value` of
the 64-bit word: at a width other than 64 the output is the word's low
bits, whatever the input held there.

The two differ wherever an input's narrower widths are not its word's low
bits, which a logical shift right makes (each width is shifted on its
own). Smallest program, checked by evaluation:

```
Function(parameters := [0, 1], body := compose(leaf([LogicalShiftRight(64, 2, 1, 4)]),
    compose(Loop([2], 0, [3], 4, leaf([Move(64, 5, 3), Const(1, 6, 0)]), 6, [5], [7], 8),
        leaf([Resize(8, 64, 9, 7)]))), result := 9, also := [])
```

At bound 0 and `a = 256`: the old run answers 16 (`word_value(16)` at
width 8), the translated program 0 (`256`'s width-8 view is 0, shifted).

So the translation is not exact for such a loop, and the loop case of the
theorem cannot hold without a change. The pass path is exact: both sides
bind the state from words.

Ways out, not decided here:
- Copy as a word: a copy whose value is `word_value` of the source's word
  (`Resize(64, 64, o, i)` is that by `ofNat(toNat x) = x`), if the lowering
  places it as it places a `Move` (today `Resize` to a word from 64 goes
  through `retagged(Narrow(64), Word)`, not the `Move` path).
- Run the bound-zero case through the plain loop's own output binding.
- [[bytes-level-single-width-locals]]: with one width per id the copy and
  the binding agree.

A loop whose bound the path knows is a nonzero constant has no such branch
(`runs_once`), so the loop case can be proved for those first.

## Log

- 2026-12-15: Resolved with Resize(64, 64, output, input) on the zero-trip path when all widths must be reset. The proof in bytes_level_from_function_ir_copies.hthr preserves mixed carry and copy cases and refuses a destination that would destroy an unread input. The regression in lib/_tests/native/bytes_level/bytes_level_zero_trip_tests.hthr returns 16 on both runs for a shifted input of 256 and zero iterations.
