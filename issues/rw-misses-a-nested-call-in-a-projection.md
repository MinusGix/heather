---
title: Rewriting a projection misses a rule when the argument is another call
status: open
labels: [bug,tactics,rw]
area: tactics
created: 2026-12-29
updated: 2026-12-29
---

In `examples/javascript/operators.hthr` a rule tells how `!` evaluates an operand. Applying it to `!!x` or `!(x === y)` needs the entire operand and state written out in the proof.

This smaller example fails at `by rw(step)` on `16c4f2d19`.

```heather
import std::core;

struct Test<S> { run: S → Bool }
fn Test::both<S>(x, y: Test<S>) → Test<S> { Test::mk(λ s => x.run(s) && y.run(s)) }
fn flip<S>(x: Test<S>) → Test<S> { Test::mk(λ s => ! x.run(s)) }
theorem step<S>(x: Test<S>, s: S): flip(x).run(s) = ! x.run(s) { Refl() }
theorem nested<S>(x, y: Test<S>, s: S):
    flip(x.both(y)).run(s) = ! x.both(y).run(s)
{
    by rw(step)
}
```

The checker reports `rw found no ‘flip(_).run(_)’ in the goal`, then prints `flip(x.both(y)).run(s)` on the left. `by rw(step(x.both(y), s))` checks. The rule with the argument left open also works when the argument is a variable.

## Done when

The example checks with `by rw(step)`. In `Host::double_not` and `Host::not_strict_eq`, `rw(Host::not_step)` can rewrite the outer evaluation without repeating its arguments.

## Log

- 2026-12-29: Reproduced on clean master `318cda327d7ef09b6e28eb423b968cdfd4d9985e`. Supplying both arguments explicitly checks there.
