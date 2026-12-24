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
