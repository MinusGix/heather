---
title: Proofs about loops over words need the same small steps each time
status: open
labels: [k1,omega,loops,ergonomics]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

From writing theorems about six programs in [bench](../bench/README.md). Each of these is a line or more in every proof about a `for` or `while` over
machine words. All start with `import std::word;`.

**1. `omega` doesn't reduce a function that is applied inside a word**, and the loop rules give such goals.

```heather
theorem inner(i, n: u64, h: i < n): ((|q: u64| q + 1)(i)).toNat() == i.toNat() + 1 { by omega }
```

> omega: counterexample to (|x: u64| x + 1)(i).toNat() == i.toNat() + 1

In a real loop the message shows the term already reduced, so it looks as if `omega` couldn't add. One writes `have next: (i + 1).toNat() == i.toNat() + 1 := by omega;` first.

**2. `omega` doesn't look through the counter of `for i in n`.**

```heather
theorem number(i, n: u64, h: BitVec::op_count().number(i) < BitVec::op_count().number(n)): i < n { by omega }
```

> omega: counterexample to i.toNat() < n.toNat()

`have less: s.fst < n := more;` helps, since the two are the same by computation.

**3. A `&&` whose second part needs the first is opaque.** That is what `while i < n && xs[i] != c` gives.

```heather
theorem goes(xs: List<u8>, i, n: u64, c: u8, fits: n.toNat() <= len(xs), test: (i < n && xs[i] != c) == true): i < n { by omega }
```

> omega: counterexample to i.toNat() < n.toNat()

`Condition::also_left` gets the first part out. For a test that failed there is no such lemma. This one is accepted, and would fit into `condition.hthr`:

```heather
also_at_fails(b, then, x): (e: b == x) → ¬(Condition::also_at(b, then, x, e) == true) → b == false ∨ ∃ h: b == true, then(h) == false
```

**4. `Loop::count_by_rule` can't take `f::loop`**, as the other rules can. It wants the counter and the body again, and says `expected: Operator::Count::<?0>, found: Loop<…>`.
A rule of the usual shape takes `l`, `same: l == Loop::count_by(c, n, body)`, and an invariant about a `Nat` and the state, and is 12 lines.

**5. No lemma goes from `for x in xs` to `foldl`.** `Loop::run(l, (xs, s)) == foldl(xs, λ s a => body(a, s), s)` would make "this loop is that fold" one line.

**Done when** `omega` closes 1 to 3, and 4 and 5 are in `lib/std/core/loop.hthr`.
