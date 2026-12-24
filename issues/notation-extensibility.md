---
title: "Notation: fixed forms, open symbols"
status: open
labels: [frontend, syntax, design]
area: language
created: 2026-07-24
updated: 2026-12-24
milestone: [none]
---

Mathlib shows that notation is worth a lot. Lean and Coq pay for it: anyone may add new forms, so
what a file means to the parser depends on its imports. Heather took another way, with Minus, on 2026-07-24:

**The forms are fixed. The symbols are open. No library extends the parser, ever.**

A file can then be read, formatted and coloured without its imports. Only what a symbol *means* depends on them.

## How far it is

A symbol belongs to a function or to a field of a class, by `as`
([class-notation-design.md](../docs/language/class-notation-design.md)):

```heather
fn pow as ^<K: Semiring>(x: K, n: Nat) → K { … }
class Add<A> { add as +: A → A → A }
```

Classes can take the operators of arithmetic and order. Functions can take `^`, `∑`, `∏` and `|_| <=`. That is all: a library
that wants `⊞` is told "expected operator", and `⊓`, `∪` or `⊆` can't be given a meaning
([[append-and-other-operators-k1]]).

## What the plan still says

There are few forms and many symbols:

| Form | Examples | Today |
|---|---|---|
| Between two terms | `a ⊞ b`, `s ⊆ t` | a fixed list |
| Around a term | `⟦t⟧`, `⌈x⌉`, `‖x‖` | only `\|x\| <= e` |
| Binding a variable | `∑ i < n, f(i)`, `⋃`, `∫` | `∑` and `∏`, ranges only |
| With a small mark | `+_Z`, `⟦R⟧_s` | no |

- How tightly a symbol binds comes from its kind and is never declared: `⊆ ≈` as comparisons, `⊕ ∪` as sums, `⊗ ∩` as products. The
  symbols of a judgement bind most loosely, so `Γ ⊢ t ⦂ T` needs no form of its own.
- A mark is glued to its symbol. `+_Z` binds like `+`.
- `\sum` is a way to type `∑` in an editor, not a spelling in a file.
- Tactics, `match` and matrix literals are not notation. The first two are language, and the last is a list in brackets.

Turned down: symbols declared in a package file. A file couldn't be read without it.

The careful side is the safe one. A fixed grammar can be opened later, and an open one can't be closed. Agda has only
operators with holes and one form for binders, and that carries most of its mathematics.

## When

When a library needs a symbol that it can't have. Write the case down here.

The text before the move to K1: `git show legacy-final-2026-12:issues/notation-extensibility.md`.

## From merged issues

- [[surface-syntax]]: What Minus asked of the syntax on 2026-07-23: Rust as the model for good programs, but not to the letter. No macros as in Rust, no programs or goal-changing tactics as in Lean, and no extensions of the parser.
- [[decorated-relation-symbols]]: Uses for marks on relations: `<ᵢ`, `≤ᵢ`, `=ᵢ` for the quiet comparisons of IEEE floats, `<ₜ`, `≤ₜ` for their total order, `≤ₗ` for the order of pairs, `≈ₛ` for a second equivalence. The mark is part of the symbol, and only what the symbol means depends on the imports. For rounding: `○`, `▽`, `△`, and `∈` for "is one of the roundings". `≤` and `≥` for `<=` and `>=` work today.
