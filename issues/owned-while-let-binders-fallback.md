---
title: owned: a while loop makes the function's lets aliases, refusing a let-bound write after it
status: open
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
