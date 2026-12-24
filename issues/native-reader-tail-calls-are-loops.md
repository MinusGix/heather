---
title: A function that calls itself last can be read as a loop
status: open
labels: [k1,native,reader]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

A function that calls itself last is a loop, and the compiler could read it as one. Today it is refused inside of another function, and with `register native` it is a real call that takes stack each time, so no program can have it:

```heather
fn dots(out: &mut Output, n: u64) → Unit decreases n.toNat() { if n = 0 { () } else { let _ := out.send(b"."); dots(&mut out, n - 1) } }
```

> `read` can't make code for `dots`: this function calls itself. Read it on its own, and `register native` the result

`insist` and `File::send_all` of `std::world::linux` have this shape. [`sending`](../lib/native/sending.hthr) proves of each by hand that it is a `Loop`, in about 40 lines, and `register native` has the reader read the loop in its place. All of these proofs have the same form: the equation of the function on one side, `Loop::run_unfold` on the other, and induction on the measure.

**What it takes.** The reader has the equation of the function already, since it reads one that calls itself from that. A step of the loop is the same body, with `Again` where it calls itself and `Done` everywhere else. One theorem would do for all: a function that solves the equation of a loop is that loop (`Solution` in `lib/std/core/loop.hthr`).

**Done when** `dots` is read without a proof by hand, and `sending.hthr` can go.
