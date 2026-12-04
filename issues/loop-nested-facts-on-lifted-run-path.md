---
title: Loops: feed a nested loop's kept facts to the outer decrease on the lifted f::run path (runtime fn, owned fn)
status: open
labels: [language,loops,ergonomics]
area: language
milestone: [lang-sequencing,nh-ownership]
created: 2026-12-04
updated: 2026-12-04
---

On the lifted `f::run` path — a `runtime fn`'s loop that carries facts,
and an `owned fn`'s loops (a prefix generator) — a `while` nested in a
branch of another `while` is given the monotone invariants the outer loop
needs ([[loop-auto-decreases-and-monotonicity]]: `__startN <= i`,
`i <= n`), but the outer loop's decrease does not read them:

```heather
runtime fn scan_words(sp: u64, n: u64) → u64 {
    let mut i: u64 = 0;
    let mut count: u64 = 0;
    while i < n {
        if i.eq_bit(sp) { i := i + 1; }
        else {
            i := i + 1;
            count := count + 1;
            while i < n { if i.eq_bit(sp) { break; } i := i + 1; }
        }
    }
    count
}
// refused: this recursive call must decrease the measure, and
// `(n - i__2__4).toNat() < (n - i).toNat()` was not proved automatically
```

The same loop in a pure `fn` checks (the loop combinator path: the facts
ride in the state record, are bound as `__held` after the inner loop, and
the closer releases them around its squashed found decrease).

Two gaps on the `f::run` path (`Lift::lift_while`'s generic arm in
`crates/elab/src/loops.rs`):

1. It makes no `#keeps` theorems and sets no `Lift::held`: only the
   `mut self` method arm (`Lift::keeps`) and the combinator arm do. The
   generic arm needs `f#run#keepsK` stated over the run's result (the one
   local, or `f#State`'s fields), proved by `induct` as `Lift::keeps` is —
   including the `\0brk` leaves, which stop at a moved state.
2. The outer decrease is the `decreases` lowering's obligation
   (`measure::lift_obligation`), an unsquashed `<` with the body's `let`s
   substituted: a squashed `__held` there cannot be released into it. Read
   it through `Squash::recover` (the facts are decidable word comparisons),
   or carry it as the obligation's evidence as the loop's own fact
   parameters are.

Probe: `lib/_tests/native/runtime/runtime_lifted_loops_tests.hthr`,
`scan_words` (an `expect-error` today). Whether an `owned fn`'s reflector
accepts a loop with invariant parameters should be checked alongside.
