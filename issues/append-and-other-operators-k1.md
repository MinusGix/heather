---
title: Give ++, ⊓ and ⊔ a meaning
status: open
labels: [syntax, elaborator, library, notation, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`++` joins two lists or two strings in every book. Today:

```heather
import std::core; import std::num; import std::data;
def a: List<Nat> = [1] ++ [2];
```

```
error: define Concat in scope to use ++
```

Strings say the same. With `fn Concat<A>(xs, ys: List<A>) → List<A> { append(xs, ys) }` in the file it works, but
a file has room for one such function, so not for lists and strings both. The old library used `++` on
more than 10,000 lines. The new one writes `append(append(a, b), c)`.

Other operators parse and have no meaning either:

- `⊓`, `⊔` for meet and join. `class L<A> { meet as ⊓: A → A → A }` says "a class can't give this
  operator a meaning". `++`, `∙` and `∘` say the same.
- `f ∘ g` is decided in [[functions-written-pointwise]]. `f ≫ g`, which
  `docs/style-guide.md` recommends, is refused.

## Wanted

- A function gets `++` as others get `^`: `fn append as ++<A>(xs, ys: List<A>) → List<A>`. That is the
  rule that Minus decided for `^`, `∑`, `∏` and `|_| <=`
  ([class-notation-design.md](../docs/language/class-notation-design.md)): a symbol belongs to a function by `as`,
  several functions can have one symbol, and the type decides.
- `[1] ++ xs` takes the type of its elements from the other side.
- `omega` knows that `len(xs ++ ys) = len(xs) + len(ys)`, and `simp` has the laws of `append`.
- A lattice gives its operations `⊓` and `⊔` by `as` in the class, as `add as +` does.
- `mconcat(++, xss)`, an operator passed as a function, worked before. Decide if it comes back.

## From the audit of 2026-12-24

- `~x` for the complement of a word says "unknown name `~`". `BitVec::complement` is there. `!x` at a word is an error too.
- An operation that a theorem takes can't have a symbol. `theorem t<A>(op as ∙: A → A → A, a, b: A, h: a ∙ b = b ∙ a): …` was used in 18 files of the old library. Today `as` after a parameter is read and dropped, and the message is "unknown name `∙`". The rule is the one for a field of a class: the symbol means `op` inside the declaration.

## Done when

`[1] ++ xs ++ [2]` and `"a" ++ s` check in one file, goals print them so, and a lattice class can use `⊓`.
