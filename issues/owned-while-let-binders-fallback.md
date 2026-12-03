---
title: "owned: after a loop with a state record, later lets reach the reflector substituted (a let-bound write after it is refused)"
status: closed
labels: [ownership,io,elaborator]
area: heather-in-heather
milestone: [nh-ownership]
created: 2026-12-03
updated: 2026-12-03
---

An `owned fn` whose `while` loop carries a `decreases` measure falls back
from `let` binders to aliases (the measure's proof needs to see through the
function's `let`s), and then a `let`-bound world call after the loop is
refused by the reflector:

```heather
owned fn m6(w: &mut io::World, buf: &mut List<u8>) → u64 {
    let mut s: u64 = 0;
    let mut left: u64 = 5;
    let mut stop: u64 = 0;
    while stop < left decreases left.toNat() {
        left := left - 1;
        buf[0] := 1;
        s := s + 1;
    }
    let put = io::write(&mut w, 1, buf, s);
    if put.eq_bit(s) { 0 } else { 1 }
}
```

```
`owned`: a part of `write`'s call, which writes a place, is read where no
`let` binds the call: it would run once per part read. Bind the call with
`let` … in a function whose `let`s are binders (its `let`s fell back to
aliases where a type or a proof needed to see through one)
```

The same body with `for i in 0..most` in place of the `while` compiles.
`filters.hthr`'s `wc_c` works around it by making its final `io::write`
inside the digit loop's last pass (`if q.eq_bit(0) { … io::write … }`).

Wanted: the binder lowering keeps binders in a function with a `while`
(only the loop's own lifted function needs to see through the measure's
`let`s), or the fallback keeps world/`&mut` calls bound.

## Log

- 2026-12-03: Narrowed (the title's guess was wrong: no fallback to aliases happens, `HEATHER_LET_REDEX_TRACE` reports none, and `statements::elaborate` does choose a binder for each later `let`). What the reflector meets is different: after a loop whose result is a state record (any `while`, or a `for` that assigns two or more words), the term under the loop's `let` binder (past its `__let_eq` λ) is no redex any more ("it is no application of a λ"): every later computational `let` arrives substituted. `owned fn q7(…) { let mut len = 1; let mut p = 10; for _i in 0..most { len := len + 1; p := p * 10; } let a: u64 = n + 5; …while… { s := s + a; buf[0] := 1; } s }` reaches the reflector as `q7#ret{w, .buf(q7#loop2_run(add(n, 5), …)), .s(q7#loop2_run(add(n, 5), …))}`, the same after a one-word `while`; after a one-word `for`, `a` stays a binder. The same loss refuses m6 above (the `let put = io::write(…)` after the `while` arrives substituted, so each part read is a separate call). Not yet found: where the term under the loop's binder is contracted (the redex construction, `HaveValue::redex`, is as designed; the second, alias-mode elaboration in the trace is only the family's `unfold` theorem). The reflector now reflects a loop's call once per path (`owned`'s `loop_seen_or`), so the duplicated loop no longer runs, and writes, once per field read; a `let`-bound world call after such a loop is still refused (m6).
