---
title: A chain of equalities given in reverse keeps rewriting earlier links
status: closed
labels: [ground,perf]
area: tactics
milestone: [none]
created: 2027-01-01
updated: 2027-01-01
---

Give `ground` the equations `a[n] = a[n-1]` through `a[1] = a[0]`, and ask for `f(a[0]) = f(a[n])`. On this branch the `ground/reversed equalities` generator used 3,850 elaboration steps at 16 links, 10,802 at 32 and 34,691 at 64. The arguments of `f` are variables, and the types of the intermediate equalities agree. Replacing the right side of each link every time we find a new equation is wasteful.

## 🔴 ALSO FAILING ON MASTER

The first draft used 128 links, which puts more than 256 parameters in one declaration. On `master` at `1ab363b1e600165c73351bb27f336e1a42542938` and on this branch the 64-link case passed, and 128 failed with `telescope too long` (1 of 2). This limit is intentional. Stop at 96 links to measure the tactic.

## Done when

A proof relates the endpoints in either order, including through applications of the same function with a fixed result type. Doubling the number of links should take about twice the work in the tactic. An unrelated chain, even with a cycle, must prove nothing about these endpoints.

## Checked

The [path search](../crates/elab-v2-arena/src/tactics/ground/links.rs) joins the links of a shortest path in a balanced tree. If more than half the links point back, it proves the opposite equation and turns the result once. `ground/reversed equalities` now takes the following steps in the release checker.

| Links | Elaboration before | Elaboration after | Kernel before | Kernel after |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 1,622 | 1,030 | 882 | 906 |
| 16 | 3,850 | 1,858 | 1,899 | 1,955 |
| 32 | 10,802 | 3,514 | 4,765 | 4,894 |
| 64 | 34,691 | 6,829 | 13,838 | 14,137 |
| 96 | 72,159 | 10,222 | 27,390 | 27,717 |

On this example the kernel pays a little more to check the explicit path. With 64 links in the presence of other function arguments, the two orders both took 6,930 elaboration and 14,316 kernel steps. A cycle with a bridge to the other endpoint proved the goal, and removing the bridge failed with `ground: can't prove`. Both kernels replayed all 907 entries of the combined examples, including a 96-link path.
