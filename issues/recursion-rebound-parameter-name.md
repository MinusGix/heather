---
title: A recursion is refused when an arm rebinds a parameter's name, and accepted when renamed
status: open
labels: [frontend,recursion,elaboration]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A recursion through a function field is refused when an inner `match` arm
reuses the parameter's name for its field, and accepted once the name is
changed. The x86-64 model's instruction parser
([[rattle-x86-model-adoption]], `Decode/Parser.lean`, `upTo`) has this
shape:

```
inductive Parse<A> { Got(a: A), Bad, Long, Maybe(d: Nat, rest: Parse<A>), Next(k: Nat → Parse<A>) }
fn Parse::upTo<A>(self p: Parse<A>, left: Nat) → Parse<A> {
    match p {
        Next(k) => match left { Zero => Long, Succ(left) => Next(λ b => k(b).upTo(left)) },
        Maybe(d, rest) => Maybe(d, rest.upTo(left)),
        Got(a) => Got(a),
        Bad => Bad,
        Long => Long,
    }
}
// error: this recursive `match` on `left` sits under a branch that depends on
//        `p`, which its recursive calls change, …
```

The recursion is on `p`: every call passes a subtree of it (`k(b)`,
`rest`). The `match left` is a case split, and the call under `Succ(left)`
passes the arm's field, which is smaller than `left` but need not be. Two
readings go wrong:

- `recursion::guard_param` takes the inner `match left` as the recursion,
  because a call passes the arm's field there (`descends_through`). As the
  recursion it sits under the branch on `p`, which the calls change, and
  the planner refuses that rightly
  ([[recursion-branch-on-varied-parameter]]). The enclosing guard on `p`,
  which the same calls descend, should have stood.
- With `Succ(left2) => … upTo(left2)` the declaration checks (by recursion
  at the top). With `Succ(left)` it does not: the generalizer
  (`generalize::varying_params`) reads an argument spelled with the
  parameter's name as the parameter passed unchanged, even where an arm
  rebinds the name, and `top_default_param` gives up on any parameter whose
  name is rebound in the body. A name decides it, where the term should.

## Tried and reverted

A rule in `guard_param` that keeps the enclosing guard when the inner
match's calls also change the guard's parameter, together with counting a
rebound name as varied in `varying_params` and `varied_params`, accepted
`upTo` and the probes beside it. It refused
`lib/std/tactic/cutsat_solver.hthr`'s `derive_subsum_le_go`, which the
library proves terminating today: there the outer `match rem` is a split,
the calls pass a computed `rem2` at `rem`, and the recursion is the
`match fuel` inside. Changing `rem` is not descending it. The rule has to
ask whether the calls pass a field the enclosing guard's arm binds (`k(b)`
under `Next(k)`), not whether they pass something other than the
parameter.

## What the copy does

The importer renames a pattern variable nested in a constructor pattern
that rebinds a parameter's name in a recursive function (`Succ(left2)`),
marked with this issue's slug (`scripts/lean-import/translate.py`,
`rename_shadowing`).

## Acceptance

- `upTo` above checks as written, and `two.upTo(1).feed([3, 4]) = Maybe(0, Long)`
  by `refl` (probe: `lib/_tests/std/core/recursion_case_split_tests.hthr`).
- `derive_subsum_le_go` still checks.
- Renaming a bound variable never changes whether a declaration checks.
