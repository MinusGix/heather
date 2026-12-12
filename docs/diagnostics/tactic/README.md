# tactic: a tactic did not close its goal

`tactic/<name>` is the report of the tactic `<name>` (underscores become
dashes: `bv_omega` is `tactic/bv-omega`). A `by name(…)` failure is the
named tactic's, whatever the name, so this family is open:
`tactic/grind-using` is as valid as `tactic/omega`.

The message is the tactic's own: what it read, where it got stuck, often a
counterexample. A counterexample means the claim is false as stated, not
that the tactic is too weak.

## What to do

- Pick the solver for the domain (`docs/proof-guide.md` §5): `omega` for
  linear `Nat`/`Int`, `bv_omega` for words, `ring` for polynomials,
  `linarith` for ordered fields, `by sets()` for membership.
- Checking-position tactics need an expected type: `let h: T = omega;`.
- Pass the facts it needs: `omega(h₁, h₂)`.
