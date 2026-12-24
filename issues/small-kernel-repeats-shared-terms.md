---
title: The small kernel checks a shared subterm once per use
status: open
labels: [kernel,performance,sharing]
area: kernel
created: 2026-12-23
updated: 2026-12-24
---

`crates/k1` infers the type of a subterm again each time it meets it, even when it is the same node in the same
context. The elaborator puts the value of a `let` in place of each use, so this block costs twice as much with
every line:

    let x1 = pair(x0, x0); let x2 = pair(x1, x1); let x3 = pair(x2, x2); …

The growth test (`crates/k1-corpus/tests/growth.rs`) has it as `lets used twice`: 6 lines take 1,548 steps and 12
take 98,309. A proof by `omega` over n chained facts costs about ×5 for twice the facts in this kernel and ×2.5 in
the fast one. That had another cause, and is repaired: the kernel unfolded calls whose arguments were equal ([[small-kernel-opens-structures-first]]).

The fast kernel remembers the type of each open term with the environment it was found in
(`judge.rs::infer_value`). This kernel is meant to be small enough to read in one sitting, so a table there has to
be worth its lines. `heather replay` gives up on a declaration that takes too many steps, so nothing wrong is
accepted either way.

A loop that changes two variables through calls has the same cost, in the equation that Heather writes for it:

```heather
import std::core; import std::num; import std::data::list::list; import std::cost::operation;

fn one<F: Operation<ℕ, ℕ>>(f: &mut F, x: ℕ) { let _ = f.call(x); }
fn call_all<F: Operation<ℕ, ℕ>>(f: &mut F, n: &mut ℕ, xs: List<ℕ>) { for x in xs { one(&mut f, x); n := n + 1; } }
```

20 million steps aren't enough for one of its entries. Without `n` all of the file is replayed. I haven't looked at the term, so the cause is a guess. Seven such equations in `lib/std/cost`,
for instance `push_all::loop_eq` and `merge#agrees`, and what rests on them, are most of the 21 that `costs_in_the_small_kernel` leaves unfinished.

The other large cost in this kernel is [[proofs-in-definitions-as-theorems]].

## Done when

The case `lets used twice` in `growth.rs` no longer carries this issue, or we decide that the cost is acceptable and say so in the
kernel's documentation.
