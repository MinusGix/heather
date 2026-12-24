---
title: Leave out data that is only there for proofs (Erased)
status: open
labels: [ownership, native, runtime-fn, lost-in-cutover]
area: heather-in-heather
milestone: [nc-reader]
created: 2026-11-25
updated: 2026-12-24
---

Some data is there only for proofs: the order in which two files were written, the version of a
key, everything that a counter has seen. It has to be in the program, so that a theorem can speak
of it, and it shouldn't cost anything when the program runs.

The library has a type for this, `Erased<A>` (`lib/std/core/erased.hthr`), whose text says that compiled code
leaves it out, and that nothing checks this yet. It is half true:

```heather
struct Seen { n: u64, history: Erased<List<Nat>> }

fn add(s: Seen, x: u64) → Seen { Seen::mk(s.n + x, Erased::mk(Cons(x.toNat(), s.history.value))) }

fn peek(g: Erased<u64>, x: u64) → u64 { g.value + x }
```

- `by read` refuses `add`: "`read` can't make code for `List<Nat>`: the function gives something of this
  type back, and no register or buffer holds it."
- `by read` *accepts* `peek`, and the "erased" number becomes a real argument in a register.

Proofs are fine: a field `Squash(P)` is left out of parameters and results.

## What should happen

- An `Erased<A>` is left out everywhere: in parameters, fields, results and loop variables.
- A function whose code would need such a value is refused, and the message names the place where it is
  used: "`g` is only there for proofs, and this needs it at run time".
- The function's theorem holds for every value of what was left out, and says what the result's
  erased part is.

## Done when

`add` compiles to one addition, `peek` is refused with that message, and `Both` of
[the design for programs](../docs/language/outside-world-design.md) (§5), whose `order` is only for proofs, keeps no list at run time.

The old toolchain did the first two for parameters and some records:
`git show legacy-final-2026-12:lib/_tests/native/runtime/runtime_erased_tests.hthr`.

The text before the move to K1: `git show legacy-final-2026-12:issues/runtime-erased-field-answers.md`.

## From merged issues

- [[runtime-erased-field-callers]]: A call that hands on an `Erased` value, inside a record or alone, is left out in the same way.
