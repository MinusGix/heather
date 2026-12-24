---
title: "Give each arm of a `match` the equation of its case, and use it in the goal"
status: open
labels: [elaborator, proofs, match, lost-in-cutover]
area: language
created: 2026-12-22
updated: 2026-12-24
---

A proof about a program follows its branches, and in each branch it has to know how the test came out. The old checker told it. Today an arm gets nothing.

## What is refused today

**1. Naming the equation of an arm.**

```heather
theorem pick(c: Bool, P, Q: Sort, yes: c = true → P, no: c = false → Q): P ∨ Q {
    match h: c { true => Inl(yes(h)), false => Inr(no(h)) }
}
```

    unknown name `h`

**2. The same for one pattern.** `if let h: Some(x) = o { … } else { … }` doesn't parse: "expected := or = after pattern, found `:`".

**3. A goal that reaches the tested value only after unfolding.** The split doesn't replace `side(b)` there, because the goal doesn't show it:

```heather
fn side(b: Bool) → b = true ∨ b = false { match b { true => Inl(Refl()), false => Inr(Refl()) } }
fn half(b: Bool) → Nat { match side(b) { Inl(_) => 1, Inr(_) => 2 } }
theorem halves(b: Bool): half(b) = 1 ∨ half(b) = 2 { match side(b) { Inl(_) => Inl(Refl()), Inr(_) => Inr(Refl()) } }
```

    `Refl()` proves an equality only when both sides compute to the same value

The most common case of this is a lemma about a function with an `if`:

```heather
fn mx(a, b: Nat) → Nat { if a <= b { b } else { a } }
theorem le_mx(a, b: Nat): a <= mx(a, b) { if h: a <= b { h } else { by omega } }
```

is a type mismatch at `h`. What works is a line for each branch:

```heather
if h: a <= b { have e: mx(a, b) = b := Condition::taken(h); by omega }
else { have e: mx(a, b) = a := Condition::skipped(h); by omega }
```

**4. The same after an outer arm.** When a function has a match inside a match, the goal has to be reduced again in each outer arm before the inner match looks for its value.

**5. An induction hypothesis that mentions the value.** In

```heather
fn walk(d, n: Nat) → Nat { match d { Zero => 0, Succ(k) => match n { Zero => 0, Succ(m) => Succ(walk(k, n)) } } }
theorem walk_shape(d, n: Nat): walk(d, n) = (match n { Zero => 0, Succ(_) => d })
```

the split on `n` has to change the hypothesis about `k` too. Today it doesn't, and `rw` with the hypothesis says "found no `walk(k, n)` in the goal", since the goal speaks of `Succ(m)`.

The old library used `match h: e` in 386 files, 323 of them not tests: more than any other form that is missing now.

## What should happen

`match h: e` and `if let h: p = e` give each arm `h: e = C(…)`. Every arm sees the goal and the hypotheses with the value replaced, also where the value shows up only after unfolding. If a goal hides it so deep that the split misses it, the message says so.

This is the most common thing that [the compiler sketch](../examples/compiler-sketch/sketch.hthr) works around, and the proofs of the new compiler will meet it in every branch. The ways around it: take the decision as an argument (`find_round`), a lemma for each branch (`take_yes`, `take_no`), or a value passed after the `match` as a function.

The `else` of an `if let` could get evidence too, that the pattern can't match: `¬ ∃ x, o = Some(x)`. Where to start: `crates/syntax-v2/src/parser.rs` reads `match h: e` as a match on `h` with the result type `e`. Old designs: [[match-with-equation]], [[match-equation-in-every-arm]], and `git show legacy-final-2026-12:docs/language/matching-and-recursion.md`.

## Done when

The five programs check, and `find_round` in the sketch no longer takes its two decisions as arguments.
