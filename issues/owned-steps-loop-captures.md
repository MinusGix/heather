---
title: owned fn: a words-only loop cannot read an earlier lifted loop's result
status: closed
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
- 2026-12-03: Fixed in owned.hthr's `reflect_steps_call`. A loop over words now captures the plain locals in scope and the plain values already reflected (memo entries, state aliases), not only the word parameters (`steps_caps`). The loop calls its step reads from outside, and the fields read of them (`.a(seqk#loop1_run(…))`, the surface's `let` substituted in), are reflected before it where their locals are in scope (`free_loops`, `hoist_loops`); a plain one is remembered under its spelling (`fv:` memo, `outer_value`). Captures the body never reads are dropped by the world erasure's renumbering (`steps_unused`, `erase_body`), so a capture costs no state word unless used. `render` also now spells a λ's or an arm's binders by depth, so a `Loop::steps` call's memo key matches across reads (before, each read re-reflected the loop). `seqK` above compiles and answers 8 for n = 4; wc_c (filters.hthr) uses it.
- 2026-12-03: Ported onto master's let binders: a words-only loop's captures are now the enclosing function's plain `let` values and their plain parts (`owned`'s `let_caps`), replacing the memo hoisting master removed.
