---
title: "The checker crashes while it looks for the type that a list literal should become"
status: open
labels: [bug, frontend]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::linear;
import std::number::field;

instance<K: Semiring, n: ℕ> Operator::FromList<Vector<K, n>, K> { from_list := λ xs => Matrix { entry: λ i _ => or_pad(nth(xs, i), 0) } }
instance<K: Semiring, m, n: ℕ> Operator::FromList<Matrix<K, m, n>, List<K>> { from_list := Matrix::from_rows }

fn orders → Matrix<Rat, 2, 2> { Matrix::of([[3, 2], [1, 4]]) }

theorem coffee_and_cake: solve(orders, [17, 19]).is([3, 4]) { Refl() }
```

The second instance has a mistake (`m, n: ℕ` has to be `m: ℕ, n: ℕ` there), and its message comes. But before it:

```
thread '<unnamed>' panicked at crates/elab-v2-arena/src/solve.rs:675:19:
index out of bounds: the len is 67 but the index is 101
```

The way there: `made_from_list` → `tried` → `instance_in_from` → `instance_from` → `format_in` → `beta_inside`. So it writes a message about a term that is gone, since `tried` has taken back what it made. Without the theorem, or with the second instance corrected, nothing crashes.

## Done when

The program above gives its one message about the instance, and none of the other callers of `tried` can print a term that was taken back.
