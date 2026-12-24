---
title: An equation needs parentheses in the type of a have and as an argument
status: closed
labels: [syntax,parser,ergonomics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

The type of a `have` or `let` may be an equation, and so may an argument. If more stands before or after the `=`, both need parentheses:

```heather
import std::core; import std::num; import std::data::list::list;

theorem a(x, y: ℕ): 0 = 0 { have h: x = y → y = x := λ e => sym(_, _, e); Refl() }
theorem b(x: ℕ, e: x = 3): 0 = 0 { have h: x = 3 ∨ x = 4 := Inl(e); Refl() }

theorem holds(P: Sort, h: P): 0 = 0 { Refl() }
theorem c(xs: List<ℕ>, b: ℕ, e: len(xs) = b): 0 = 0 { holds(len(xs) = b, e) }           // checks
theorem d(x, b: ℕ, e: x + 0 = b): 0 = 0 { holds(x + 0 = b, e) }
theorem f(p: Pair<ℕ, ℕ>, b: ℕ, e: p.fst = b): 0 = 0 { holds(p.fst = b, e) }
theorem g(x, b: ℕ, e: x = b): 0 = 0 { holds(x = b, e) }
```

| | Message |
|---|---|
| `a`, `b` | "expected ;, found `:=`", at the `:=`, which is right where it is |
| `d`, `f` | "expected ), found `=`" |
| `g` | "there is no parameter `x` here. If this argument is an equation, write it in parentheses: `(x = …)`" |

The same types are fine as the statement of a theorem. All of them check with parentheses.

- In `a` and `b` the type is read up to its second `=`, since an `=` may also begin the value (`let x: T = v`). A statement that has `:=` further on could be read to there.
  When `=` for a value is gone ([[one-spelling-pass]]) there is nothing left to guess. The type is read in `crates/syntax-v2/src/parser.rs`, with `Context::Binding`.
- `d` and `f` can only be equations, since the name of an argument is one word.
- `g` really has two meanings. Its message says what to write (2026-12-24).

`lib/std/cost/union_find.hthr` has such parentheses in the type of a `have`.

## Done when

`a`, `b`, `d` and `f` check, and `g` says what to write.

## Log

- 2026-12-24: One more: `have h: i + 0 = if i = i { i } else { 0 } := by omega;` says "expected ;, found `:=`" at the `:=`, also with parentheses around the `if`. `(if i = i { i } else { 0 }) = i := …` and `i + 0 = (i) := …` do parse. Found in [paths.hthr](../lib/std/linear/paths.hthr). It is read now, and so is a `match` there.
- 2026-12-24: Done. In the type of a `have` or `let`, every `=` before the `:=` belongs to the equation. In a call only `f(name = v)` names a parameter, so `holds(x + 0 = b, e)` and `holds(p.fst = b, e)` are equations. `holds(x = b, e)` says that no parameter is named `x`, and that an equation has its own parentheses. Tests: `crates/k1-cli/tests/claims.hthr` and `claims.rs`.
- 2026-12-24: Also in the body of a `fn` that returns a `Sort`, behind an arrow in parentheses: `fn f(G: Sort, a, b: ℕ) → Sort { G ∧ (a <= b → a = b) }` says "expected type" at the second `a`. The same type is read in the statement of a theorem, and with `(a = b)` in parentheses. Found in lib/std/cost/native/notes.hthr, where a struct with two fields reads better anyway. It is read now too.
