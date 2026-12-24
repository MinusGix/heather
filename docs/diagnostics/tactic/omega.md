# tactic/omega

`omega` did not close a linear arithmetic goal over `Nat`/`Int`. It reads
the goal and the hypotheses it is given (and the context), and reports
where it got stuck, or a counterexample when the claim is false.

## Usual causes

- A fact it needs is not in its reach: pass it, `omega(h)`.
- A term it treats as an atom: a stuck `match` inside a guard, a call it
  cannot open. Name the call's value with a lemma about it.
- Non-linear arithmetic (`a * b` with both open): use `ring` or `nlinarith`.
- A counterexample: the goal is false as stated; check the bounds.
- "It can't work out `i * j` from the other numbers": `omega` doesn't multiply
  unknown numbers. It takes the product for one more number. Prove what you need
  about it first.

## What to do

- `docs/proof-patterns.md` §3 lists what `omega` reads (truncated `-`, Bool
  guards, `Exists.proof`) so you can drop the glue it no longer needs.
