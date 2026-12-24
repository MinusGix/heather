---
title: Generators re-evaluate a let-bound value at every use (no sharing)
status: closed
labels: [performance,metaprogramming,elaboration]
area: heather-in-heather
milestone: [hih-passes]
created: 2026-12-12
updated: 2026-12-24
---

A generator body (a function returning `Tac<List<Decl>>`, run when
`gen def name = …` elaborates) re-evaluates a `let`-bound value at **every
use**. The same value passed as a function argument is evaluated once. So
`let x = e; … x … x …` costs one evaluation of `e` per occurrence of `x`,
and an occurrence inside a lambda costs one per call of the lambda.

**Repro** (a scratch file importing logic, bool, nat, list, option, string,
tactic, owned):

```
fn slow(n: Nat) → Nat { List::range(n).foldl(λ acc k => acc + List::range(k).len(), 0) }
fn use8(x: Nat) → Nat { x + x + x + x + x + x + x + x }
fn by_let(name: String, v: String) → Tac<List<Decl>> {
    let x = slow(300);
    pure([Decl(AsSource("fn " ++ name ++ "() → Nat { " ++ nat_key(x + x + x + x + x + x + x + x) ++ " }\n"), name, [], NatLit(0), NatLit(0))])
}
fn by_arg(name: String, v: String) → Tac<List<Decl>> {
    pure([Decl(AsSource("fn " ++ name ++ "() → Nat { " ++ nat_key(use8(slow(300))) ++ " }\n"), name, [], NatLit(0), NatLit(0))])
}
by_let def a = "";
by_arg def b = "";
```

`--timings`: `a` takes about eight times as long as `b`, and `b` takes about
the same as evaluating `slow(300)` once. The kernel gate is negligible in
both, so the whole difference is the generator's evaluation.

**Where it bit.** `Regex::table` (`lib/std/text/regex/regex_table.hthr`) was
written as `let states = explore(…); Table(bs, states.map(λ q =>
row_of(bs, states, q)))`. The `states` inside the lambda re-ran the whole
exploration once per row. For a 35-state token grammar, rendering the table
in `native_regex def` took about 8 s. Staging it through function parameters
(`Regex::table_cut` / `table_by` / `table_of`) took it to about 1 s, and
nothing else changed. A first attempt that hoisted per-class
representatives into another `let` made the generator three times *slower*,
because that `let` was then recomputed inside the recomputed exploration.

**Why it matters.** Library code reads `let` as "compute once". A rewrite
that adds a `let` to avoid recomputation can silently multiply cost. The
workaround (one function per stage) is unobvious, and it is now written into
`regex_table.hthr` with a comment pointing here.

**Want.** `let` in evaluated code (generators, `heather eval`, tactic
bodies) is shared, i.e. call-by-need or strict at the binding. If the
elaborator zeta-expands `let` before evaluation, the evaluator should
instead see a binder it can share. Check whether `heather eval` and tactic
bodies behave the same way. The repro above, run through `eval`, is the
quickest test.

## Log

- 2026-12-12: `heather eval` shows the same behaviour, so this is not specific to generators. With the repro's `slow(200)` and eight uses, and about 4.3 s of module loading subtracted (measured as `eval '0'`), one evaluation takes about 0.8 s, the `let` form about 4 s and the argument form about 1.1 s. Measured once, with a test suite running alongside, so read these as ratios rather than times.
- 2026-12-12: Related: [[elaborated-let-sharing-lost]] (closed 2026-12-01) fixed the *elaborated term*, so a `let` is one shared node. This issue is about *evaluation*: the evaluator still recomputes that shared node at each use, because it has no binder to memoise on. The fix probably belongs in the same place, sharing results by node identity during evaluation as the term already shares them.
- 2026-12-24: Closed: merged into [[generators-in-the-language]]. The code layers that caused it are gone; the requirement is kept
