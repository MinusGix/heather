---
title: `if i = j` doesn't find its test in a goal with `A.entry(i, j)` or `A[i, j]`, though it does through a function
status: open
labels: [elaboration,ergonomics]
area: language
milestone: [math-finite]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::core;
import std::num;

struct Table { entry: ℕ → ℕ → ℕ }

fn one → Table { Table { entry: λ i j => if i = j { 1 } else { 0 } } }

fn Table::at(A: Table, i, j: ℕ) → ℕ { A.entry(i, j) }

theorem by_at(i, j: ℕ, same: i = j): one.at(i, j) = 1 { if here: i = j { Refl() } else { by omega } }

theorem by_entry(i, j: ℕ, same: i = j): one.entry(i, j) = 1 { if here: i = j { Refl() } else { by omega } }
```

`by_at` checks. `by_entry` is refused:

> error: `Refl()` proves an equality only when both sides compute to the same value  
> goal: one.entry(i, j) == 1  
> left: if i == j { 1 } else { 0 }  
> right: 1

`if here: i = j` opens functions in the goal to look for its test. `at` is a function, `entry` is the field of a structure, and there it doesn't look.
The left side in the message shows that the test is there after computing.

It matters for matrices, since `A[i, j]` is `A.entry(…)`, and many matrices are made by an `if`: the identity, a diagonal, the roads of a graph. With `A.at(i, j)` it worked by luck.

**Workaround**: `rw(one);` before the `if`. If the structure is made further inside, as in `(roads ^ 0)[i, j]`, a function around it, like `at` above.

**Done when** both check, and `one[i, j]` too, with an instance of `Operator::Index`. There the test is written `(i, j).fst = (i, j).snd`, so it is only the same after computing.
