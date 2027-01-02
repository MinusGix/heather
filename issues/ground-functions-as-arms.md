---
title: ground unfolds a recursive function wrongly when its arms are functions
status: closed
labels: [ground,tactics]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2027-01-01
---

A recursive function whose arms are functions is unfolded wrongly by `by ground` when its first argument is a number:

```heather
import std::core;
import std::num;
import std::tactic::ground;

fn half(n: Nat) → Nat → Nat {
    match n {
        Zero => λ _ => 7,
        Succ(_) with (ih) => λ i => match i {
            Zero => 5,
            Succ(i) => ih(i)
        }
    }
}

theorem by_looking: half(1)(1) = 7 { Refl() }

theorem by_ground: half(1)(1) = 7 { by ground(half) }
```

`by_looking` holds. `by_ground` fails with ``ground: can't prove `7(0) == 7` ``. So `7`, which is no function, still has an argument: it looks as if the argument
of the inner call isn't used up. For `half(2)(1)` it is `7(0, 0, 0)`, where the answer is 5. `half(1)(0)` works, as no inner call is left there.

With `Option` as the result, the wrong term reaches the kernel, which refuses it: `error: K1 rejected declaration`, with no hint that `ground` made it. That happens for a list with `None`s and
a lookup, `theorem t(x: Nat, no: slot_at(nothing(2))(1) = Some(x)): Empty { by ground(slot_at, nothing) }`, where both functions are written as in
[memory.hthr](../examples/compiler-sketch/memory.hthr) (`never_written` there goes around it). Nothing false is accepted.

A `match` whose arms are functions because of a proof in the pattern does the same. In [copy.hthr](../examples/world/copy.hthr),
`fill_whole` splits on `out.close.finish`, a `Finished<W>(all)` whose `complete(w, whole)` has a proof about `w`. After its `have all`,
`let came := Input::reads(from); by ground(fill, came, all, copy_drains(input, writer(draft)), out.close.kept, Arrived)` gives a
term that the kernel refuses. The proof there goes around it with `rw(fill, …)` and a `match`.

A list as the first argument gives the refusal even when the goal is a hypothesis (met in `lib/std/graph/spanning.hthr`, `UEdge::bridge`):

```heather
fn f(xs: List<ℕ>) → ℕ → ℕ {
    match xs { Nil => λ x => x, Cons(_, _) with (c) => λ x => c(x) }
}

theorem t(xs: List<ℕ>, e, a, b: ℕ, h: f([e, ..xs], a) = b): f([e, ..xs], a) = b { by ground(h) }     // K1 rejected declaration
```

With `match xs generalizing (x) { Nil => x, Cons(_, _) with (c) => c(x) }` and `x` as a second parameter, `t` holds. `List::label` in `lib/std/graph/link.hthr` is written like that now, which is also easier to read.

## Done when

`by_ground` above holds, the second example and `t` hold, and all three are tests. A proof by `ground` that the kernel refuses should also say that `ground` made it.

## Log

- 2027-01-01: The number, list and slot examples check on Wave A. Another case is an arm that returns a function of two arguments.
  In [ground/tests.hthr](../lib/std/tactic/ground/tests.hthr), `alternating(2, x, up(1000000))` and
  `alternating(3, up(1000000), x)` both return `x`. Both proofs exhausted the depth limit at `1ab363b1e600`.
  They check when the evaluator first steps the match and then applies the arguments to the result. The CLI test
  `a_recursive_arm_uses_its_own_arguments` also asks for the other argument and expects a refusal.
- 2027-01-01: Recursing on a list of length two or three instead of on a number gave the same two failures at
  `1ab363b1e600`. For a plain tree the induction hypotheses follow all the constructor fields, in field order.
- 2027-01-01: [The regression tests](../lib/std/tactic/ground/tests.hthr) now cover both results of the
  nested number match (`both_zero`, `only_second_zero`), the missing slot (`never_written`) and the given
  equation on a list (`given_call`). Both kernels checked these four declarations. The request to name the
  tactic on a kernel refusal remains open.
- 2027-01-01: On the diagnostic pass the elaborator now checks the closed statement of a finished
  `ground` proof before asking the kernel to check its body. A type mismatch in the latter names
  `ground`. An unfinished goal, an ill-typed statement or a resource limit leaves the original
  diagnostic alone. The unit test covers a correct proof, a bad goal and a bad proof.
  All 65 elaborator unit tests and all 35 CLI diagnostic tests passed.
