# Follow a C block across calls

A caller can observe one event, answer it with a new heap and continue
the **same** block. This gives us a place to connect a second proof,
for example a lock implementation, without assuming that the first
call has no effects.

In [this small test](tests.hthr), `first` and `second` can each
replace an integer. The grammar binds `else` to the inner `if`.

```c
if (first())
    if (second()) { return; }
    else bad();
commit();
```

The first call sees `x`. Supply a true result and the new state `y`,
then stop at the second call.

```heather
theorem pending(x, y: ℕ): IsTrace(calls, body.execute(machine, x),
    TAns((true, x), (true, y), TCall((false, y))))
{
    by c_interact
}
```

Here `true` and `false` in commands identify the two functions. In
answers they give the condition's value. Try replacing the second
argument `y` with `x`. No instance can justify that stale read. If
both conditions succeed the explicit return skips `commit`. If
only the first succeeds the model reports the failure from `bad`.
If the first fails `commit` sees its updated state.

* [Syntax](syntax.hthr) reads nested blocks, null statements,
  `if`, `else` and `return;`. Supply parsers for conditions and
  simple actions in the particular dialect. The nesting bound is
  derived from the input.
* [Execution](eval.hthr) interprets both kinds of expression in a
  state and an [interaction tree](../../../lib/std/codata/itree/core.hthr).
  A failing primitive returns `Err`. Early return, failure and normal
  fallthrough have separate rules. There is no loop unrolling here.
* [`c_interact`](../tactic/interact.hthr) proves the standard library's
  [`IsTrace`](../../../lib/std/codata/itree/trace.hthr) directly. It
  follows silent steps and the selected answers. It requires a pending
  call or an exact return at the end. `TEnd` is a legitimate empty
  observation in the library and deliberately insufficient here.

The trace verifies what happens **given** each answer. To show a real
program takes that path one must also prove the answers come from its
callees or state the corresponding service assumptions. The four open
path proofs and the rule required 75 entries in a dependency slice.
Both kernels replayed them in under 20 ms here. This excludes parsing,
type checking, slicing and process startup.
