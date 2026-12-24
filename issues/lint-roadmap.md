---
title: "Warnings: the lints worth having, with --review and --fix"
status: open
labels: [tooling, lint, diagnostics, design, ergonomics, lost-in-cutover]
area: language
created: 2026-08-22
updated: 2026-12-24
milestone: [none]
---

`heather check` gives errors and nothing else. The old command also gave
warnings: 20 lints, `check --review` for advice that cost more to find, and
`check --fix`, which made the change and checked the file again. The code is
`git show legacy-final-2026-12:crates/elab/src/lint.rs` and
`git show legacy-final-2026-12:crates/cli/src/fix.rs`.

Today this file checks without a word:

```heather
import std::core; import std::num; import std::data; import std::crypto;
fn a(n: Nat) → Nat { let spare = n + 1; n }
fn b(xs: List<Nat>) → Nat { match xs { Nil => 0, Cons(x, rest) => 1 } }
fn c → List<Nat> { Cons(1, Cons(2, Nil)) }
fn d(b: Bool, n: Nat) → Nat { match b { true => n, false => n } }
fn e(f: Nat → Nat, xs: List<Nat>) → List<Nat> { map(xs, λ x => f(x)) }
```

## Lints worth having

On in every check. Each says something that is nearly always a mistake or left over.

| Lint | Example | Instead | Old lint |
|---|---|---|---|
| A local that nothing reads | `let spare = n + 1; n` | remove it | wanted, never built |
| A pattern variable that nothing reads | `Cons(x, rest) => 1` | `Cons(_, _) => 1` | `unused-pattern-binder` |
| An import that adds nothing | `import std::crypto;` above | remove it | `unused-import` |
| A list spelled by hand | `Cons(1, Cons(2, Nil))` | `[1, 2]` | `manual-list-construction` |
| A step that does nothing | `chain(Refl(), h)`, `flip(flip(h))` | `h` | `redundant-eq-combinator` |
| A decimal that the type can't hold exactly | `0.1` in a binary float, once decimals are back | say so | `inexact-literal` |
| An answer thrown away | `<- a;` where `a` gives a value other than `Unit` | `let _ <- a;` | wanted, never built |

Only with `--review`. These need a second look at the declaration, or are a
matter of taste.

| Lint | Example | Instead | Old lint |
|---|---|---|---|
| A `J` that `rw` can do | `J(λ x _ => P(x), p, h)` | `rw(h)` | `j-rewrite` |
| A motive that can be left out | `match b : λ y => y = y { … }` | `match b { … }` | `redundant-match-motive` |
| A `match` applied to a hypothesis | `λ h => (match n { … })(h)` | the hypothesis inside the arms | `match-function-application`, `redundant-match-convoy` |
| A lambda around one call | `λ x => f(x)` | `f` | wanted, never built |
| All arms are the same | `match b { true => n, false => n }` | `n` | wanted, never built |
| A type argument that would be found | `Some<Nat>(n)` | `Some(n)` | wanted, never built |
| A named operation that has a symbol here | `le_trans(add(a, b), c)` | `le_trans(a + b, c)` | wanted, never built ([[stdlib-surface-style-lint]]) |
| A prefix that most names of a file share | `seg_len(t)`, `seg_join(t, u)` | `t.len()`, `t.join(u)`, in a namespace | new. `scripts/prefixes` does it from the text |
| Arguments given one by one | `f(a)(b)` | `f(a, b)` | wanted, never built |

Spelling (`|x| e`, `And<P, Q>`, `= proof;`) isn't here. The formatter does that
([[one-spelling-pass]]). An arm that can't be reached is an error today, so it
needs no lint.

A named operation stays when it is passed on as a function (`foldr(add, 0, xs)`), and `f(a)(b)` stays when `f(a)` means something
by itself.

## What the old ones taught

- A lint that has to elaborate again costs a lot: the one for motives took 41% of
  the time of one file. Such a lint belongs to `--review`.
- Never report code that a person didn't write. The lowering of `decreases`
  and of loops made matches with motives, and the lint complained about them.
- "Not used" has to know all uses: a test of a statement `if`, a type
  argument, and a hypothesis that `omega` or `grind` reads from the scope. A name
  that starts with `_` is quiet.
- Leaving out a motive has to be tried through the kernel, not only through the
  elaborator. Three proofs about `Int` passed the first and failed the second.
- A fix is a place in the file and the new text, made by the lint. `--fix` changes only the files that
  were named, checks them again after each round, and puts everything back
  if one no longer checks. Two fixes that overlap are refused. If a comment would be
  lost, no fix is offered.
- Warnings never make a check fail.

## From the audit of 2026-12-24

- `heather explain-import file module` said which names of a file need an import. The checker already records which modules a declaration read, for the cache (`crates/k1-modules/src/lazy.rs`), so an unused import can be found without checking again.
- Tests to translate: `git show legacy-final-2026-12:crates/elab/tests/warnings.rs` (45) and `git show legacy-final-2026-12:crates/elab/tests/import_lint.rs` (17).

## Done when

- The lints of the first table are back, with `--fix` for those that have one answer.
- `lib/std` checks with none, or each one that is left has a reason.
- `--review` gives the second table.

The text before the move to K1: `git show legacy-final-2026-12:issues/lint-roadmap.md`.

## From merged issues

- [[lint-proof-apply]]: With `--review`, a proof `outer(middle(inner(h)))` of three or more steps could be offered as `apply outer; apply middle; …`. A matter of taste, so last.
- [[match-motive-surface-audit]]: In 2026-10, 180 of 379 sampled motives in the library were unnecessary. The new library has about 830 written motives and 410 calls of `J`. Another way to write a motive, `match e return …`, was turned down, because `return` leaves a function.
