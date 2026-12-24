---
title: A match on an indexed type is accepted and then rejected by the kernel
status: open
labels: [frontend, elaboration, motives, bug]
area: language
created: 2026-12-24
updated: 2026-12-24
---

The elaborator accepts two kinds of match on a value of an indexed type, and the kernel then says
only `K1 rejected declaration`. A user can't tell from that what to change.

```heather
import std::num;

inductive T: Bool → Sort {
    a(b: Bool): T(b),
    c: T(true)
}

fn flip(x: Bool) → Bool {
    match x {
        true => false,
        false => true
    }
}

// The index is not a variable.
theorem one(b: Bool, r: T(flip(b))): r == r {
    match r {
        a(_) => Refl(),
        c => Refl()
    }
}

// The type of another local, `g`, has the index in it. With `match r generalizing (g)` this is fine.
theorem two(b: Bool, r: T(b), g: T(b) → Bool): g(r) == g(r) {
    match r {
        a(_) => Refl(),
        c => Refl()
    }
}
```

For `one`, a motive that takes the index and an equation would do, or an error that says that the
index has to be a variable. For `two`, the elaborator could generalize `g` itself, or name it in the
error.

This came up in `lib/x86`, where the operands of an instruction have types such as
`Reg(Size16Up::size(size))`. The way around it is a lemma for every size, with `generalizing`:
`Reg::through` in `lib/x86/Thread/Insn/Recipes.hthr`.
