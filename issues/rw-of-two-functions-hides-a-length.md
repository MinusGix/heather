---
title: After rw of two functions, omega does not see that a list is shorter
status: open
labels: [rw,omega,decreases]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

In [asking.hthr](../examples/loops-sketch/counting/asking.hthr), replace the proof of `merge_is` by this:

```heather
rw(merge::asking, merge);
match (xs, ys) {
    (Nil, _) => ?a,
    (Cons(x, more), Nil) => ?b,
    (Cons(x, more), Cons(y, rest)) => { have ih := merge_is(key, more, [y, ..rest]); ?c },
}
```

    error: decreases proof failed for `merge_is`: omega: counterexample to len(more) + len([y, ..rest]) < len([x, ..more]) + len([y, ..rest])
      [match more { [] => 0, [_, .._] with (ih) => Succ(ih) } = 0, …, len(more) = 1]

So `omega` has `len(more)` twice, once as it is and once opened, and doesn't see that they are the same. The claim that it should prove is the same as without the `rw`, where it proves it. With `rw(merge, merge::comparisons)` it works, and `rw(merge::asking)` can follow after the
recursive call. The sketch does that.

**What I know:** it needs a statement with `∧` in which `merge::asking` occurs twice. With only the first half it works. A smaller copy, with a `Method` without questions, a list without a key and no `Compare`, doesn't show it.

I haven't looked for the cause in the elaborator.

## Done when

`merge_is` can start with `rw(merge::asking, merge, merge::comparisons);`.
