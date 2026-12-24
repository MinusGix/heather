---
title: The state of a loop with two variables isn't a Pair
status: open
labels: [elaborator,proofs,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A loop that changes two variables has them as a pair in its state. It is a pair of the kernel and not the library's `Pair`, and a proof about the loop meets it:

```heather
import std::core; import std::num; import std::num::facts;

fn count(n: ℕ) → Pair<ℕ, ℕ> { let mut a := 0; let mut b := 0; for i in n { a := a + 1; b := b + 2; } (a, b) }

theorem a(n: ℕ): count(n).fst = n {                                                             // checks
    Loop::count_rule(count::loop(n), Refl(), λ i s => s.fst = i, λ i s h ih => by omega, (0, 0), Refl())
}
theorem b(n: ℕ): count(n).fst = n {
    Loop::count_rule(count::loop(n), Refl(), λ i (s: Pair<ℕ, ℕ>) => s.fst = i, λ i s h ih => by omega, (0, 0), Refl())
}
theorem c(n: ℕ): count(n).fst = n {
    Loop::count_rule(count::loop(n), Refl(), λ i s => match s { (a, b) => a = i }, λ i s h ih => by omega, (0, 0), Refl())
}
```

`b` is "type mismatch", without the two types. `c` is

    error: this pattern takes a type with one constructor apart, and `Sigma(|_: Nat| Nat)` isn't one

and `let (a, b) := s;` says the same. `count(n) = count::loop(n).run((0, (0, 0)))` can't be stated either: "expected: Pair<Nat, Nat>, found: Sigma(|_: Nat| Nat)".

The state of three variables is `Sigma(|_: Nat| Sigma(|_: Nat| Nat))`, so an invariant speaks of `s.snd.snd`, without names. The type of the state is made by `pack`, called from
`library_loop` in `crates/elab-v2-arena/src/loops.rs`. The pair of the counter and the state beside it is already a `Pair`.

A related surprise: `f::loop` takes only the parameters that the loop reads. `count::loop` for a `count(n, a, b)` takes `n`, and one argument too many is the error
"expected function". The list of parameters is only found by asking with a hole.

Seen in `lib/std/cost/binary_counter.hthr`, where the invariant of `count_to` is about `s.0` and `s.1`.

## Done when

`b` and `c` check. Best would be the names of the variables: `λ i ⟨a, b⟩ => a = i` ([[lambda-takes-a-pattern]]), or a state with fields `a` and `b`.
