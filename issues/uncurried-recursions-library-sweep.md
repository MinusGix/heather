---
title: Give recursive proofs their hypotheses as parameters, with generalizing
status: closed
labels: [stdlib,cleanup,elaboration,proofs]
area: language
created: 2026-09-05
updated: 2026-12-24
---

Many proofs by recursion still take a hypothesis through a function, because an older checker couldn't carry it into the
recursive case. The statement then has an arrow where a parameter belongs, and each case starts with a `λ`:

```heather
theorem low(n: Nat, f: Nat → Nat): (∀ i: Nat, i < n → 0 < f(i)) → n <= total(n, f) {
    match n {
        0 => λ h => by omega,
        Succ(k) with (ih) => λ h => { … }
    }
}
```

`generalizing` says the same in the usual order. Callers can then leave `h` to the scope, and the message for a missing proof
names it:

```heather
theorem low(n: Nat, f: Nat → Nat, h: ∀ i: Nat, i < n → 0 < f(i)): n <= total(n, f) {
    match n generalizing (h) {
        0 => by omega,
        Succ(k) with (ih) => { … }
    }
}
```

`lib/` has both: about 840 uses of `generalizing`, and 378 cases with an `ih` followed by a `λ` (counted by a text search on
2026-12-24, and some of those are right as they are). `lib/std/num/nat.hthr` is done. `range_nonneg` in
`lib/std/num/rat.hthr` and much of `lib/std/tactic/sat/lrat.hthr` aren't.

## Work

Do a file when it is open for another reason, or together with the conversion to the style in
`docs/library/program-and-proof-style.md`. Changing a statement changes its callers, from `low(n, f)(h)` to `low(n, f, h)`.

Keep the arrow where the statement is about a function, as in a law of folds that holds for every start value.

The text before the move to K1: `git show legacy-final-2026-12:issues/uncurried-recursions-library-sweep.md`.
