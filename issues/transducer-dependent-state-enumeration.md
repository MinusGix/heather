---
title: Compare state enumerations across transducer walks (a dependent state type proves a false equation)
status: closed
labels: [kernel,soundness]
area: kernel
created: 2026-12-07
updated: 2026-12-07
---

The bit-transducer acceleration (`crates/kernel/src/eval/transduce.rs`)
tabulates a fold's state arguments by position in an enumeration of each
argument's type. The enumerations stored in the class
(`Transducer::state_enums`) are those of the representative walk, in which
every earlier state argument takes its first value. Each table row is probed
at the value in that position of the enumeration of the type *at that row's
own earlier arguments* (`values[pick % values.len()]`), and at run time
`state_of_call` reads an argument's position in the representative's
enumeration. The only cross-check between a row's walk and the
representative's was `walk.modes != shape.modes`.

When a state argument's type depends on an earlier state argument
(`s₂ : T(s₁)`), the two enumerations differ, in length even, and a row is
probed at one value and looked up at another. With

```
T(inl _) := Unit + Unit            -- [inl ⟨⟩, inr ⟨⟩]
T(inr _) := (Unit + Unit) + Unit   -- [inl(inl ⟨⟩), inl(inr ⟨⟩), inr ⟨⟩]
```

the row `(s₁, s₂) = (1, 1)` was probed at `s₂ = inl(inr ⟨⟩)`, where the
step's bit is `0`, and the run-time argument `s₂ = inr ⟨⟩` was read at
position 1 and looked up in that row. The machine answered `0` for a fold
whose first bit is `1`; conversion accepted the false equation and
`check_term` accepted `refl : Id(Bit; first_bit(fold …); 0)`, at literal and
unary lengths 1 and 3. The rewriter (`reduce.rs`) computes `1`.

Reach: `check_term` on hand-built terms. Not tried from the surface: it needs
a fold into a function type whose state arguments are finite types with the
second depending on the first, which `match`-compiled recursion can produce
in principle.

Fix: a row's walk must agree with the representative's enumerations as well
as its modes (`Walk::agrees_with`, at the three probing sites); a fold where
it does not is not of the class and is evaluated as the fold it is.
Regression tests: `crates/kernel/tests/eval_acceleration_boundaries.rs`
(`transducer_state_enumeration_depends_on_an_earlier_state`, its controls,
and three boundary tests of the affine, window and synchronous classes
against the rewriter).

Found by [[kernel-soundness-review]].

## Log

- 2026-12-07: Fixed: `Walk::agrees_with` compares `state_enums` as well as `modes` at the three probing sites; `transducer_state_enumeration_depends_on_an_earlier_state` in `crates/kernel/tests/eval_acceleration_boundaries.rs` fails without it.
