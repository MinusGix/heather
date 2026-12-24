---
title: `ground` applies a number to an argument
status: open
labels: [tactics,ground]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

When a recursive function returns a function, `ground` can build a term in which a number is applied to an argument.
This true statement isn't proved:

```heather
import std::core;
import std::num;
import std::data::list::core;
import std::tactic::ground;

fn last(ns: List<Nat>) → Nat → Nat {
    match ns { Nil => λ n => n, Cons(n, _) with (rest) => λ _ => rest(n) }
}
fn count(n: Nat) → Nat → List<Nat> {
    match n { Zero => λ _ => Nil, Succ(_) with (rest) => λ p => Cons(p, rest(p)) }
}
theorem right(ns: List<Nat>, h: ns = [0]): append(count(last(ns, 0), 0), [7]) = [7] { by ground(h) }
```

    error: ground: can't prove `count(0(0), 0) ++ [7] == [7]`

`0(0)` should be `0`. It seems that `last(ns, 0)` became a number, and that the second argument was then given to it once more.

In a larger goal the same mistake ends with an internal message, `constructor arity`, from `crates/elab-v2-arena/src/nominal.rs`, because `Zero` has an argument too many there:

```heather
import std::core;
import std::num;
import std::tactic::ground;
import native::machine::no_plan;

namespace Native {
    theorem t(p: Planned, params: List<Ty>, ways: Ways(), picked: Picked, chosen: picked.ok = true):
        (finish_with(usual_convention, p, system_v(3, ways), params, ways, picked)).ok = true { by ground(chosen) }
}
```

`needs_no_plan` in `lib/native/machine/no_plan.hthr` puts its conditions together with `both_hold` by hand, and `ground` can't be tried there for this reason.

**How often it matters:** in the proofs about ownership (`lib/native/owning/proofs`, those of part 5) I replaced 50 equations that are proved by hand with `by ground`. It proved 10. 17 of the other 40 ended with
`constructor arity`. An example is `have refs_: len(K.refs) == len(ps)` in `calls_drawn.hthr`, with functions such as `find: Path → Thing → Option<Thing>` in scope.

## Done when

The first example is proved, and the second fails with a goal that one can read.
