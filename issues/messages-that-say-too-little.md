---
title: Ten small programs whose message doesn't say what to write
status: open
labels: [diagnostics,syntax]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

Found while building the notation, and still there on 2026-12-24. Each is a natural thing to write, and the message says what the checker missed and not what to do.

| Written | The message | It should say, or do |
|---|---|---|
| `import std::data::list;`, which is a folder | there is no such file. Did you mean `std::data::list`? | "`std::data::list` is a folder. Import a file in it, such as `std::data::list::list`" |
| `match h {}` for `h: None = Some(k)` | expected inductive | take it as proved, since no value has both forms. `by ground(h)` does it |
| `∀ now, P(now)` | expected : after universal binder, found `=` | "Write the type, as in `∀ now: State, …`", or take it from the body as `λ now` does |
| `∀ (x: ℕ, y: ℕ), P` | expected identifier, found `(` | "Write `∀ x, y: ℕ, P`" |
| `let g := (+);` and `(+)(x, y)` | unknown name `+` | what is missing: a sign alone is a function only where its type is expected, as in `insertion_sort(<=, …)` |
| `struct B<T> as ℤ { … }` | expected {, found `as` | "Only a type without parameters can have a sign" |
| `apply (h(3));` | tactic `apply` requires an expected type | [[apply-before-parenthesis]] |
| `inductive T { C(g: ℕ → Sort, x: T) }` | K1 rejected block | which universe the constructor needs: `inductive T: Sort(1)` |
| `if h: x = c { … }` below an `∃` in a goal | nothing, and `simp` leaves the `if` | simplify below the binder |
| `rw(f::loop_eq)` where the loop is at its end, at `(Nil, i)` | type mismatch | which argument has the other type |

## Done when

Each row has a test in `crates/k1-cli/tests` with the new message, or works.
