---
title: Messages that don't say what is wrong
status: open
labels: [diagnostics, ergonomics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Mistakes that people make every day, tried with the checker of 2026-12-23. The message
says what the elaborator missed, and not what the reader should do.

| Written | Printed | Should say |
|---|---|---|
| `fn f(n: Nat) → Nat { f(n + 1) }` | `unknown name `f`` | the call doesn't go down, and which `decreases` was tried |
| `f(n, 1, 2)` for a function of two | `expected function` | `f` takes 2 arguments, and 3 were given |
| `f(n)` for a function of two | `expected Nat, found Nat -> Nat` | `b` is missing |
| `go(x)` with `<A: S>` and no instance | `no instance` | no instance of `S<Option<Bool>>`, because it needs `S<Bool>` |
| `a = b;` as a statement | `expected an `if` statement` | this only states something. To assign, write `a := b` |
| `n + 1; n` | `expected an `if` statement` | this value is not used |
| `Some(x, y) => …` | `pattern arity`, under the whole match | `Some` has 1 field, and 2 are written |
| `match b { x => 1, true => 2 }` | `missing arm` | the second arm is never reached |
| `match h { Refl() => … }` for `h: a = b` | `expected inductive` | use `rw(h)` or `J` |
| `Fin(f)` where a constructor `Float::Fin` was meant | `expected Nat, found Bool` | the type `Fin` was found; `Float::Fin` is the constructor |
| `tw(Succ, 1)` | `` `Succ` takes 1 argument, got 0 `` | nothing: `mapo(Some, 2)` works, so this should too |
| `fn f(n: Nat, h: n = 0 := Refl())` | `K1 rejected default`, under the whole function | a proof that depends on the call: write `:= by decide` |
| `x + y ≈ y + x` in a `Ring`, `by ring` | `ring expected a Id` | `ring` needs a `CommRing` |
| `x: Lst` where `Bool`, `u8` or `String` isn't imported | `unknown name `u8`` | see [[feature-implicit-module-dependencies]] |
| `m - n` on `Int` with only `std::num` | make an instance of `Operator::Sub` | see [[feature-implicit-module-dependencies]] |

`crates/elab-v2-arena/src` has about 100 messages of the form "expected inductive" or
"missing field" without a name in them. The table has the ones that a reader meets.

A mistake inside a dependent call can be reported in the wrong place, as in
the old checker. Give such a case its own line here when it comes up.

Not here: a missing match arm ([[inner-column-diagnostic-span]]), reporting more
than one error ([[check-reports-every-error]]), and codes
([[json-diagnostics]]).

## From the audit of 2026-12-24

- `no instance` prints no goal at all. `crates/elab-v2-arena/src/instance.rs` knows which instances were tried and which condition failed: with `instance<A: D> D<Option<A>>` it should say that `D<Option<Bool>>` needs `D<Bool>`, and that there is none.
- A name with a typing mistake gets no hint: `lenn(xs)` is "unknown name `lenn`", `p.widht` is "unknown field or method", `Sone(x) =>` is "missing arm", and `by omeg` is "unknown tactic". Commands and imports have "Did you mean …?" already, from `nearest` in `crates/k1-modules/src/files.rs`. The old checker had no such hint for names either.
- `theorem t(a: Nat): a = a { }` is a "type mismatch". An empty proof stood for `Refl()` in nine files of the old library. It should print the goal, as `?goal` does.

## Done when

Each line prints what the last column asks for, with a test in
`crates/k1-cli/tests/diagnostics.rs`.

## Log

- 2026-12-24: `no instance` names the class and the type: "no instance of `Write<F>`". Still open: which condition of an instance failed, as in "because it needs `S<Bool>`".
- 2026-12-24: Two more. `(by omega, h)` for `0 < 1 ∧ n = 3` prints "tactic needs an expected type", and should say that a proof of `∧` is written `⟨by omega, h⟩`. `count::loop(n, a, b)`, where the loop reads only `n`, prints "expected function", like the third row. An error behind a hole is [[hole-hides-another-error]], and an equation without parentheses [[equation-where-the-parser-stops]].
- 2026-12-24: `Lst<Nat>` says "unknown name `Lst`", as every unknown name with arguments does now. `instance Add<Point>` without the import still says `unexpected primitive arguments`, because `Add` is also a built-in name.
