---
title: owned fn: a words-only loop cannot read an earlier lifted loop's result
status: open
labels: [ownership,loops,reflector]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

A `while` over words only is reflected in place (`Loop::steps`,
`reflect_steps_call` in owned.hthr) as a function of the program whose
captures are the enclosing function's *word parameters* only. When its
test or body mentions an earlier lifted loop's result (`total` from a
loop that wrote a buffer), the reflector meets that loop's call term,
whose arguments are `&mut` sequences outside the captures, and fails with
"`owned`: local variable out of scope during reflection":

    owned fn seqK(buf: &mut List<u8>, n: u64) → u64 {
        let mut a: u64 = 0;
        for i in 0..n { buf[i.toNat()] := 7; a := a + 1; }
        let mut b: u64 = 0;
        for j in 0..a { b := b + 2; }
        b
    }

Two word-only loops in sequence work, but only because the second
re-reflects the first loop inside its own test (the result's term
substituted, [[owned-reflector-let-sharing]]). A lifted loop (one that
writes a buffer) takes its captures as call arguments evaluated outside,
so it is unaffected.

Wanted: `Loop::steps` loops capture the outer values they read (the
loop's free terms, reflected once outside) as lifted loops do.

## Log

- 2026-12-03: Still reproduces with a prefix generator's `let`s as binders (docs/language/let-and-blocks-design.md §12, [[owned-reflector-let-sharing]] closed): `seqK` above still fails with "local variable out of scope during reflection"; the `Loop::steps` node's captures are the gap, not let sharing.
