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

## Prove a short circuit

Consider `a || (b && !c)`. Suppose `left` proves that the first
test returns false and `middle` proves the same for the second.
This proves the entire guard returns false, without needing any
fact about the third test.

```heather
by c_short([false, false], ⟨left, middle, Refl()⟩)
```

Each proof concerns the actual elementary test in the supplied
interpreter. [The rule](short.hthr) consumes a proposed answer
only when C reaches the test. The final equality checks both the
computed answer and state. An extra or missing answer makes the
last obligation impossible.

The [three examples](../tactic/short_tests.hthr) include a case
where each test changes the state. Use `c_short_steps` with the
answer and resulting state for each operand, in evaluation order.
A read from the old state will fail. The tests must return
directly. For calls that expose an event, the interaction proof
above can follow the individual replies. The three examples
replayed together in both kernels (57 entries, 5 ms in the arena
and 31 ms in the reference kernel on one run).

## Reach a suffix after several statements

The [prefix proof](straight.hthr) takes the statements at the
front of a block in order. Supply one state after each statement
and a corresponding proof. In [this example](../tactic/steps_tests.hthr)
the wait test fails, an assignment executes and an `if` without
an `else` takes its false arm. Even the tests may change state.

```heather
by c_steps([t, u, v], ⟨done, write, out, Refl()⟩)
```

Each step must finish normally without a visible interaction.
For a loop with a pre-test the rule asks for a false first test.
For other compound statements the obligation is a proof that the
statement returns the specified state directly. The final equality
checks the remaining interaction tree including the state. It can
still contain deferred work, faults and loop back edges.

## Check a loop

The [loop reader](loops.hthr) accepts nested blocks, `while`,
`do ... while` and the expression form of `for`. The initializer,
test and update can be absent independently. The reader rejects
`break` or `continue` outside a loop. It uses the same interface for
tests and actions as the smaller reader above. A client supplies
the C expression grammar it actually interprets.

```c
for (commit(); first(); commit()) {
    if (second()) continue;
    else break;
    bad();
}
commit();
```

In [the checked example](again.hthr) the initializer increments the
state. After true replies from both functions, the update increments
the state supplied by `second`. A false reply to the next test leaves
its state for the final `commit`.

```heather
theorem continued(x, y, z, w: ℕ): Program::Produces(calls, counted.program(machine, x),
    TAns((true, x + 1), (true, y), TAns((false, y), (true, z),
        TAns((true, z + 1), (false, w), TRet(Ok(Exit::normal(w + 1)))))))
{
    by c_iterate(2)
}
```

The 2 gives enough depth for this observation. [`c_iterate`](../tactic/iterate.hthr)
uses `c_interact` and supplies the witness for `Program::Produces`.
Reducing it to 1 in this proof reaches a cut before the last test.
The program itself has no iteration limit. A pending call is a valid
observation. An empty prefix cannot close the tactic.

| Statement | What runs next |
| --- | --- |
| `break` | The statement after the nearest loop, without its update or retest |
| `continue` | The `for` update and then the guard, or the guard of a `while` or `do` loop |
| `return;` | No enclosing update, test or following statement |
| A failing action or test | Propagate its error including through enclosing loops |

The [interpreter](cycle.hthr) represents each back edge as a recursive
call. Ordinary C calls remain visible to the environment. The
[inductive proofs](forever.hthr) cover any finite list of true
answers followed by a false one for `while (first()) commit();`,
and rule out every return from `for (;;) continue;`. They use
[two rules](../../../lib/std/codata/itree/recursive.hthr) to add or
remove a tail call while preserving an observation. Neither proof
requires a compiler or a scheduler model.

The execution proofs above, the nested cases in `again.hthr`,
the two inductions, the tactic and `Program::refines_rec` together
used 185 entries in a slice. They replayed in 90 ms in the arena
kernel and 465 ms in the reference kernel here. This excludes
the reader proofs and time spent preparing the slice. Adding the five
positive source readings gave 471 entries. The arena kernel replayed
all of them in 62 ms. The reference kernel [reached the fuel limit](../../../issues/small-kernel-c-loops.md#separate-reading-a-loop-from-running-it)
on exactly those five with a budget of 350 million per declaration.

## Join two proofs

Take the same waiting loop twice. Let `a` and `b` be arbitrary
lists of state changes on successful tests. The final failed test of
the first loop writes `y`. The first test of the second must read `y`.

```heather
theorem twice(x, y, z: ℕ, a, b: List<ℕ>):
    Program::Produces(calls, Stmt::seq(wait, wait).program(machine, x),
        Trace::seq(calls, replies(x, a, y), λ _ => replies(y, b, z)))
{
    by c_then(all_waits(x, a, y), completed(x, a, y), all_waits(y, b, z))
}
```

[`c_then`](../tactic/then.hthr) uses the two execution proofs
and a proof of **normal fallthrough** between them. For a concrete
history the middle argument can often be `Refl()`. An early return,
error or pending call cannot justify entering the next block.
[These examples](sequels.hthr) need no shared iteration bound.

[`Segment::replace`](sequence.hthr) compares whole programs. It
asks for a refinement proof for the suffix only at normal exits
reachable from the new prefix. The [library proof](../../../lib/std/codata/itree/composition.hthr)
shows that splitting a recursive computation and joining it again
preserve exactly its finite observations. Splitting gives each part
the original depth. Joining may take the sum of both depths.

Both joins, the prefix and replacement rules and their dependencies
replayed in 27 ms in the arena kernel and 171 ms in the reference
kernel here (264 entries, excluding source reading).

## Prove a property for every allowed reply

For `while (first()) commit();`, suppose `first` may only be
called with state at most `n`. It may replace the state. A true
reply must leave room for a commit and a false reply must leave
the state at `n`. We want to justify every call and determine
the result whenever the loop finishes.

```heather
theorem wait_safe(x, n: ℕ, h: x <= n): wait.Safe(machine, room(n), x, Post::procedure(λ v => v = n)) {
    by c_safe([λ v => v <= n], ⟨h, λ v hv => ⟨hv, λ a => match a {
        (true, _) => λ lt => by omega,
        (false, _) => λ at => at,
    }⟩⟩)
}
```

The [tactic](../tactic/postcondition.hthr) takes one invariant
per loop in source order, then a proof of the generated obligations.
For the example these say that the initial state satisfies the
invariant, that the invariant permits the next call, and that the
reply either reestablishes the invariant after the increment or
gives the result directly. An obligation for a single call applies
even if the call remains pending.

| Read | What it establishes |
| --- | --- |
| [`Stmt::needs` and `Proof::verify`](obligations.hthr) | Generate obligations on the statement tree and prove that satisfying them implies safety of the actual interpreter. |
| [Loop induction](invariant.hthr) | The invariant applies before the test of a `while` or `for` and at body entry in a `do` loop. The proof covers every unfolding depth. |
| [`Stmt::safe_trace`](proof.hthr) | Given a real run and valid answers, each call meets its precondition, faults are excluded, and any exit satisfies the postcondition for its kind. |
| [Contract semantics](../../../lib/std/codata/itree/wlp.hthr) | These obligations characterize all finite observations. They do not promise progress, a reply or termination. Refinements inherit them. |
| [Examples](universal.hthr) | A `for` loop finishes at `n + 1`. Nested loops obey the bounds. After a loop followed by `return;` any two suffixes have the same traces, including prefixes that never reach the return. |

The slice for `c_safe`, the loop examples and the suffix replacement
proof had 333 entries. Both kernels checked it here (45 ms arena,
249 ms reference). This excludes reading the source, elaboration,
building the slice and the extra straight-line example `immediate`.
