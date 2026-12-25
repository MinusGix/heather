---
title: Compute a goal when one asks for it: what is left to show about compiled code
status: open
labels: [tactics,diagnostics,proofs]
area: tactics
milestone: [tac-general]
created: 2026-12-24
updated: 2026-12-25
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

## Log

- 2026-12-24: From the second round on costs (`lib/std/cost/native`):

  - **The second "Done when" is met.** `sort_better_time` is one line, as `sort_time` is. What is left to show for loops that count up is
    computed by one function (`counted`), so the bound is an equation and `Refl()` proves it, in the kernel for the optimizer's code too.
  - **What is still missing is to see the number.** If the bound in the statement is wrong, `Refl()` fails and shows only
    `goal: Native::NativeCode::counted(whole::native, …) == Native::some_for(…, |xs, n, _| 5 * n.toNat() + 2)`. With `left:` and `right:`, as for closed terms, it
    would say `4 * n.toNat() + 1`. Until then one asks with closed arguments:
    `Option::unwrap_or(f.counted(operations, f.code)(10), 0) = 1 { Refl() }` prints `left: 22`, and one guesses the formula from a few of those.
  - `?goal` for a loop that one does by hand is as before, for example in `lower_bound_time` (`lib/std/cost/native/examples.hthr`).
  - `omega` and `ring` don't see through the computed side either. So "at most `(13 * n + 8) * n + 1`" can't be shown by a tactic for code that takes less,
    and a better optimizer breaks the line until somebody writes the new number. `le_refl(_)` and `Refl()` want the exact one.
- 2026-12-24: `by compute` exists now, for something smaller: it proves an equation whose sides compute to the same value, as `Refl()` does. It changes no goal. If an open goal is to be computed, that can be a form of it.
- 2026-12-25: A wrong bound in `lib/std/cost/native` is told the right one now: "the bound that the code gives is 17 * #1 * #1 + 10 * #1 + 1, where #0 is the first argument". That is an `OrSay` around the `Refl()`. For large functions (`json_scan`, `radix_sort`, `interpreter`) there is only "K1 rejected declaration": the elaborator gives up working out the text, though the kernel works out the bound. So of this issue, "seeing the number" is done for the small ones.
