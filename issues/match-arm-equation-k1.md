---
title: A match arm doesn't know how its value came out
status: open
labels: [elaborator,proofs,match]
area: language
created: 2026-12-22
updated: 2026-12-24
---

A proof about a function that branches on `c` has to know, in each branch, how `c` came out. In K1
the arms don't get that. `match h : c { … }`, which the previous front end had, isn't accepted:

    import std::core;
    theorem pick(c: Bool, P, Q: Sort, yes: c == true → P, no: c == false → Q): Or::<P, Q> {
        match h : c {
            true => Inl(yes(h)),
            false => Inr(no(h))
        }
    }

The message is ``unknown name `h` ``. Without `h`, the arms can't use `yes` or `no`.

A second form is a goal that unfolds to a `match` on the same value. With

    fn side(b: Bool) → Or::<b == true, b == false> { match b { true => Inl(Refl()), false => Inr(Refl()) } }
    fn half(b: Bool) → Nat { match side(b) { Inl(_) => 1, Inr(_) => 2 } }

`match side(b) { Inl(_) => Inl(Refl()), Inr(_) => Inr(Refl()) }` doesn't prove
`Or::<half(b) == 1, half(b) == 2>`. The goal still mentions `side(b)`, which the split doesn't replace.

This was the most common thing to work around in the
[compiler sketch](../examples/compiler-sketch/sketch.hthr). The ways around it: take the decision as an argument
(`find_round`), have a lemma for each branch (`take_yes`, `take_no`), or pass what depends on it as a
function after the `match`. The proofs of the new compiler will meet it in every branch.

The previous front end's designs are [[match-with-equation]] and [[match-equation-in-every-arm]].

## Done when

Both examples check, and `find_round` in the sketch no longer takes its two decisions as arguments.

## Log

- 2026-12-24: The same with `if` in a proof. The branch knows the test, and the goal doesn't:

      import std::core;
      theorem t(m, n: Nat, h: m <= n): (if m <= n { 1 } else { 2 }) = 1 { if k: m <= n { Refl() } else { by omega } }

  In the first branch the goal is still `(if m <= n { 1 } else { 2 }) == 1`. `rw(Condition::taken(k));` takes the step, if the `if` is written
  in the goal. If it is inside a function such as `xs.insert(x)`, one needs a theorem for each branch first
  (`insert_le` and `insert_gt` in `lib/std/finite/sorted.hthr`).
