---
title: "Give each arm of a `match` the equation of its case, and use it in the goal"
status: closed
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

## From merged issues

- [[decidable-if-through-defined-branch]]: In the old library `min_le_l`, `min_le_r` and `max_le` worked with `if h: …`, and `le_max_l`, `le_max_r` and `le_min` did not. Try all six.
- [[if-let-negative-evidence]]: For the `else` branch of `if let Some(x) = o`: the evidence is `¬ ∃ x, o = Some(x)`, the names of the pattern do not go into it, and nested patterns compose. For a type with indices the equation may not make sense; decide that case.
- [[match-eq-false-arm-kernel-rejects]]: A test from the old checker: with `cnt(Cons(a, t), p)` branching on `p(a)`, the goal `cnt(Cons(a, t), p) = cnt(Cons(a, t), q)` under `match e: p(a)` was accepted in the `true` arm and refused in the `false` arm. The goal mentions `p(a)` only after unfolding, on both sides.
- [[match-motive-after-arm-reduction]]: Tests from the float library for the inner match of an outer arm: `Format::project_correct`, `round_odd_fin_spec`, `half_rt`, `neg_rt`. If a predicate is defined by the same `match` as the function that it is about, both copies have to be replaced.
- [[recursion-case-split-dependent-ih]]: A split whose hypothesis does not fit afterwards has to be refused by the elaborator, with a place, not by the kernel.

## Log

- 2026-12-24: Of the five programs, the third and the fifth check now, each with one more word (tried on `claude/outside-world`). `rw(half);` or `rw(mx);` at the start of the proof shows the tested value, and the
  arms then see the goal with it replaced. `match n generalizing (ih)` moves the hypothesis along, and `by ground(ih, walk)` closes the arm. Left: `match h: e` and `if let h: p = e`, which still say "unknown name `h`" and don't
  parse, and that one has to write `rw(mx)` at all.
- 2026-12-24: The same with `if` in a proof. The branch knows the test, and the goal doesn't:

      import std::core;
      theorem t(m, n: Nat, h: m <= n): (if m <= n { 1 } else { 2 }) = 1 { if k: m <= n { Refl() } else { by omega } }

  In the first branch the goal is still `(if m <= n { 1 } else { 2 }) == 1`. `rw(Condition::taken(k));` takes the step, if the `if` is written
  in the goal. If it is inside a function such as `xs.insert(x)`, one needs a theorem for each branch first
  (`insert_le` and `insert_gt` in `lib/std/finite/sorted.hthr`).
- 2026-12-24: `match f(n) generalizing (h) { … }` changes neither the goal nor `h`: only a variable is replaced. Where `h: P(f(n))` says what `f` gave, one needs a theorem about any value first. In `lib/std/data/tree/balanced.hthr` these are `popped_node` and `balanced_followed_by`, and `first_of` and `followed_by` are functions of their own only for that.
- 2026-12-24: `match h: c as M { … }` was accepted, and `h` was dropped. It is an error now ([[unread-syntax-to-restore]]). Without `as M`, the message is still that `h` is unknown.
- 2026-12-24: **Done.** `match h: e { … }` and `if let h: p = e { … } else { … }` name the equation, and an arm has the value replaced in the goal and in every fact, with or without the name. The five programs, the six lemmas about `min` and `max`, and both arms of `count` (`match-eq-false-arm-kernel-rejects`) are in `crates/k1-cli/tests/matches.hthr`. `find_round` in the compiler sketch decides by itself.
  - The `else` of an `if let` gets `h: o = None`, or one equation for each constructor that is left. That says more than `¬ ∃ x, o = Some(x)`, and nested patterns compose.
  - `h` fits both forms. A lemma asks for `f(n) = true` and gets it. A fact that said `f(n) = true → P` says `true = true → P` in the arm, and `h` proves that too.
  - A call in the goal is written out when it computes by the value itself, outside of binders. The inner calls keep their names. Fifteen older proofs in `lib/` did that step with a lemma. They had to change, and are shorter now.
  - If the goal would make no sense for another value, as `R(f(n), q(n))` with `q(n): Q(f(n))`, it stays as it is.
  - After `match d { k + 1 => match n { m + 1 => … } }`, a goal `walk(Succ(k), Succ(m))` stays written like that, since `n` is a variable. `omega` proves the fifth program. `rw` with the hypothesis finds nothing until the goal is unfolded: [[definition-branch-equations]].
