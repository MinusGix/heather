---
title: The reader should call a routine on a part of the memory from Linux by itself
status: open
labels: [native,reader]
milestone: [nc-ownership]
created: 2026-12-24
updated: 2026-12-24
area: heather-in-heather
---

In a program on the memory from Linux, a function that works on a part of it is called like this:

```heather
primes.see(h, λ ps => divided_in(ps, n))
```

`divided_in` has machine code for a buffer, and an entrance for a part of this memory comes for free. But the call has to be written by hand: a function on `Space`, its code (one call), its types a second time, and a proof of ten lines. See `space_divided` in [on_linux.hthr](../lib/native/examples/primes/on_linux.hthr), and five more in [native/growing](../lib/native/growing.hthr).

The reader could write all of that. It sees `Space::see(s, start, n, there, f)` or `Space::on(…)`, where `f` is `λ ws long => g(ws, …)` for a `g` with machine code whose first parameter is the buffer. The proof is always `one_call` with `opened_returns`, and for `on` that `g` leaves the buffer as long as it was.

**The program had to change for it.** An equation tells the reader what to call, and it can't match a function that is written out in the call. So the test got a name, `one_divides`.

Done when `growing.hthr` has none of these by hand, and `one_divides` can be written out again in `print_primes_on`.

**A call with several parts** is longer by hand: [parts_of_memory.hthr](../lib/native/examples/parts_of_memory.hthr) needs 40 lines for one that reads a part and writes two. The source is short: three `run`s go in, and two `with_run`s take what comes back. What the reader would have to find besides that is why the parts don't overlap. That is a fact about numbers for `omega`, or for a hypothesis.
