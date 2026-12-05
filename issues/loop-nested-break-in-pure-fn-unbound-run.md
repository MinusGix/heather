---
title: Loops: a breaking while nested in a pure fn's while is refused with an unbound `run`
status: closed
labels: [language,loops,bug]
area: language
milestone: [lang-sequencing]
created: 2026-12-04
updated: 2026-12-05
---

A pure `fn` (no prefix generator) whose `while` holds, in a branch, a nested
`while` that may `break` is refused on master with an unbound name:

```heather
fn scan_words(sp: u64, n: u64) → u64 {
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
// error: unbound name `run`   (at the inner `while`)
```

The outer loop takes the combinator path (`Lift::lift_while_loop`, its step
`f#step`), and the inner one, lifted inside that step's function, calls its
run by its base name (`run`), which is not in scope there. The same loop as
a `runtime fn` or `owned fn` checks
([[loop-nested-facts-on-lifted-run-path]]).

## Resolution (2026-12-05)

Not a scoping problem with the inner run: the combinator lowering
(`Lift::lift_while_loop`) spelled the library's names bare (`Loop<S, S>(…)`,
`Pass`, `Lower`, `Again`, `Done`). A module whose imports declare a
constructor named `Loop` (`rt`'s `Tm::Loop`, `function_ir`'s `Node::Loop`)
made `Loop<S, S>(…)` fail to infer ("`Loop` takes no type arguments"), so
`member_head` fell back to the ambient `run` for `.run(start)`. The lowering
now spells them `loop::Loop`, `loop::Pass`, `loop::Lower`, `loop::Again`,
`loop::Done`, as the `Loop::steps` lowering already did.

Test: `scan_words_pure` in
lib/_tests/native/runtime/runtime_lifted_loops_tests.hthr (that module
imports `rt`).
