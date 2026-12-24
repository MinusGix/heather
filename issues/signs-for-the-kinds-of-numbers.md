---
title: "ℤ, ℚ and ℝ, as ℕ"
status: open
labels: [notation, library]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Minus, 2026-12-24, about [matrices.hthr](../examples/mathematics/matrices.hthr): "We should give Rat the rational symbol".

`ℕ` is a second way to write `Nat`, and it is built into the checker. `Rat`, `Int` and the reals have none, and a definition `fn ℚ → Type { Rat }` doesn't do: `1 / 2` and `+` don't see through it.

```heather
struct Rat as ℚ { … }                                  // declared where the type is, as `fn pow as ^(…)` is

fn orders → Matrix<ℚ, 2, 2> { … }
```

- `ℤ` for `Int`, `ℚ` for `Rat` and `ℝ` for the reals. The mathematics in `lib/` uses them, with the spelling pass. Programs write `Int` and `Rat`, as they write `Nat`.
- `ℕ` could then be declared the same way, and wouldn't have to be known to the checker.
- The editor needs `\Z`, `\Q` and `\R` (`crates/k1-lsp/src/signs.rs`).

## Done when

A library type can declare its sign, the three have theirs, and `lib/std/linear`, `number`, `algebra` and `analysis` use them.

## Log

- 2026-12-24: Built, on `claude/number-signs`. `Int`, `Rat` and `CReal` declare `ℤ`, `ℚ` and `ℝ`, a type can also take `ℂ`, and [matrices.hthr](../examples/mathematics/matrices.hthr) uses `ℚ`. A type has at most one, and only these four can be declared, so `as` doesn't give a type a second name. The editor writes them for `\Z`, `\Q` and `\R`. Tests: `crates/k1-cli/tests/kinds.hthr` and `kinds.rs`.
- Left: `lib/std/linear`, `number`, `algebra` and `analysis` use them after the [spelling pass](../docs/library/spelling-pass.md). `ℕ` stays built in, because `Nat` is: there is no declaration that could say `as ℕ`. Goals print `Rat`, until [question 417](../docs/questions.md) says whether they print `ℕ`.
- 2026-12-24: The full check passes on dc9237d8f, with `claude/next` (3a713335c) merged: 1301 tests passed, 0 failed, 12 ignored, lints passed. From empty caches with `--deny-axioms`: std 35144 declarations, x86 26488, native 35913, k1 2566, c0 1938.
