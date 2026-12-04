---
title: Loops: a breaking while nested in a pure fn's while is refused with an unbound `run`
status: open
labels: [language,loops,bug]
area: language
milestone: [lang-sequencing]
created: 2026-12-04
updated: 2026-12-04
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
