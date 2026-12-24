---
title: In a recursive match, `_ => t` gives the first argument and not the inner one
status: open
labels: [elaborator,recursion,match,bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

In a recursive function, `_ => t` can give back another value than the one that the arm looks at:

```heather
inductive T { leaf(n: Nat), two(a, b: T) }

fn copy(t: T) → T {
    match t {
        two(_, _) with (a, b) => T::two(a, b),
        _ => t
    }
}
```

`copy(two(leaf(1), leaf(2)))` is not `two(leaf(1), leaf(2))`. For the inner `leaf(1)`, the arm `_ => t` gives the *whole* `two(leaf(1), leaf(2))`, since `t` is still the argument of the first call. `a` is then not `copy` of the first part. Nothing warns about it.

A function that changes one kind of node and leaves the others is common, and this is the natural way to write it. I met it in `examples/compiler-sketch/references/programs.hthr` (`only_these`), where the workaround is one arm for each constructor.

What would help, in order of preference:

1. In an arm of a match on `t`, `t` means what the arm looks at. Then `a` is `copy` of the first part.
2. An error or a warning when an arm of a recursive match uses the value that is matched on.

[A function can call itself only in a match that is its whole body](fn-recursion-means-the-function.md) is the neighbour of this: there too, `ih` is less than the function.
