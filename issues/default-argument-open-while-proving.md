---
title: A default argument of the statement is still open while the proof is elaborated
status: open
labels: [elaboration,performance,tactics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`log(y)` takes the proof of `0 < y` as a default argument, `by positivity`. In a statement
that proof is found after the body was elaborated, so a proof that computes meets a hole:

```heather
import std::analysis::functions;

theorem goal: 2 < log<CReal>(10) { ?a }
// goal: 2 < log(CReal::field.of_nat(10), ?11)

theorem fails: lt_bool(2, approx(log<CReal>(10), 800)) = true { Refl() }
// error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
```

The same proof is fine when the argument is there:

```heather
theorem ten: (0: CReal) < 10 { by positivity }
theorem named: lt_bool(2, approx(log(10, ten), 800)) = true { Refl() }
```

With 100 places the first one is fine too. So the calculation runs in the elaborator, which
allows fewer steps, when there is a hole, and in the kernel when there is none.

Wish: the default arguments of a statement are found before its proof is looked at. The
goal should show `log(10)`, and the first theorem should take as long as the second.

The proof that is found has no names a reader knows, and the printed statement shows it:

```
log(2, OrderedRing::of_nat_pos(#512(2, Succ(0), |h| #511(1 + Succ(0), …))))
```

So a library theorem can't say `log(2)`: `std_reads_back` in `crates/k1-modules/tests/read_back.rs`
reads each printed statement again. `log_of_two` in `lib/std/analysis/functions/approx/log.hthr` exists
for that reason. A printed call could leave out an argument that the default would find again.
