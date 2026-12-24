---
title: Machine code for functions that call each other
status: open
labels: [native, compiler, recursion]
area: heather-in-heather
milestone: [native-compiler]
created: 2026-12-24
updated: 2026-12-24
---

```heather
fn ping(n: u64) → u64 decreases n.toNat() { if n = 0 { 1 } else { pong(n - 1) } }
fn pong(n: u64) → u64 decreases n.toNat() { if n = 0 { 0 } else { ping(n - 1) } }
```

Both check and compute. `heather build --export ping` refuses:

    `read` can't make code for `ping`: it and the functions next to it call each other, and there is no machine code for that yet. One function that calls itself can be read

A parser is the usual case, since an expression contains expressions.

The two are one function for the checker, `ping#all`, which takes a value that says which of them is called and with what (`crates/elab-v2-arena/src/decreases/group.rs`). `read` could take that function as it takes any
that calls itself, if the value that says which one is known at each call, as it always is. The code would be one function with a number in front that says which. Two pieces of code that jump to each other would be better.

## Done when

`ping` compiles and answers as `heather run` does.
