---
title: Compute a goal when one asks for it: what is left to show about compiled code
status: open
labels: [tactics,diagnostics,proofs]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-24
---

A statement about compiled code is computed from the code, and says something simple. In `lib/std/cost/native/examples.hthr`, `memchr_time`, what is left to show for a round that goes on is

```heather
n.toNat() - (i + 1).toNat() < n.toNat() - i.toNat()
```

and `?goal` shows

```
goal: Native::Given(native::op::Native::word(Native::w64, 1), Native::read(native::op::Native::takes(…), Native::push_vals(…, …, …, …), ()), Native::Given(Native::arith(Native::plus, Native::w64), Native::read(…, …, …), Native::Advances(…, …, …, …, …, …)))
on: Native::look(Native::push(Native::push_vals([…], Native::filled(4, …, …), Native::push(…, …), (i, ())), Native::compute(Native::compare(Native::below, Native::w64), Native::read(…, …, …))), Native::Place::mk(5, Squash::mk(Refl(…)))) == true
```

`on` is `i.unsigned_lt_bit(n) = true`. One can write a proof for the short form, since both are the same by computing. But one has to guess the short form from the code, which isn't shown either: which test it is, and in which order the loop has its variables. (A hole in place of `λ i to => …` does show their types.) That took longer than the proofs did.

The number in a bound is the same problem. `le_refl(_)` proves it, but if the number in the statement is wrong, the error doesn't say which one is right. For the sieve I put 1, 2 and 3 for `n` and worked out `(6 * n + 15) * n + 6` from the three answers.

That goals are shown as they are written is right in general (they can be pasted into a `have`, `docs/proof-guide.md`). Here they need to be computed when one asks for it.

**The same for a term that goes into a proof.** For the code after the optimizer the elaborator doesn't get as far as the short form: it runs out of fuel, while the kernel computes it at once behind a `Refl()`. So `lib/std/cost/native/optimized.hthr` has the short form written out by hand, 15 lines for insertion sort, and a theorem `SortShown(n) = Ensures(…, optimized code, …) { Refl() }` to go with it. For longer code nobody would do that.

## Wanted

1. A way to see the value: `?goal` with an option, or `by compute` which changes the goal to its value and the hypotheses too. Functions that aren't about the code stay closed (`-` on words, `log2`), so either one names the namespace to open (`by compute(Native)`), or everything is computed until no `match` on a known value is left.
2. It uses an evaluator that manages an optimized program, and the proof has one `Refl()` for the kernel.

## Done when

- The goal above can be shown as `n.toNat() - (i + 1).toNat() < n.toNat() - i.toNat()`.
- `sort_better_time` in `lib/std/cost/native/optimized.hthr` is as short as `sort_time` in the file beside it.
