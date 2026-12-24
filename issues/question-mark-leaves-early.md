---
title: e? leaves the function with None or Err, and let x <- o works for Option
status: open
labels: [syntax, elaborator, library, lost-in-cutover]
area: language
milestone: [lang-sequencing]
created: 2026-12-24
updated: 2026-12-24
---

`e?` takes the value out of an `Option` or a `Result`, or leaves the function with the
`None` or the `Err`. K1 parses it and refuses it:

```heather
import std::core; import std::num; import std::data;
fn next(o: Option<Nat>) → Option<Nat> { let x := o?; Some(x + 1) }
```

```
error: unsupported expression
```

The other spelling is close. `let x <- o; Some(x + 1)` fails with "type mismatch", because the
library has no `Option::bind`. With this line in the file it checks:

```heather
fn Option::bind<A, B>(o: Option<A>, k: A → Option<B>) → Option<B> { match o { Some(a) => k(a), None => None } }
```

`Option::and_then` in `lib/std/core/option.hthr` is the same function under another name.

## Wanted

- `Option::bind` and `Result::bind` in the library, with their three laws, and one name for each
  function (`and_then` or `bind`, not both).
- A message for `<-` at a type that has no `bind`: it names the type and the function it looked for.
- `e?` in a function or lambda that returns an `Option` or a `Result`. The success is written out,
  `Some(x + 1)`, as in Rust.
- `o.ok_or(e)?` to turn a missing value into an error.
- The compiler reads it. The term is an ordinary `match`, so nothing new should be needed.

The old rules are in `docs/language/result-propagation-design.md`, and the old library used `?` about 30 times.
`?` inside a loop needs the early exit of [[pure-imperative-statements]]. `f?(x)` for a
missing proof is [[guarded-to-option-adapter]].

## Who does what (2026-12-24)

The way out of a loop is being built on `claude/blissful-goodall-qb1x8u`, for [[pure-imperative-statements]]: `return`, `break` and `continue`, in loops in loops too, and `return` before the end of a function.
It has one place that says what "leave the function with this value" is where a statement stands (in a loop, the round stops and the loop says so). `e?` can call it with the `None` or the `Err`, so it needs no
loops of its own. The notation session builds `e?` itself.

## From the audit of 2026-12-24

- Eight files of the old library used `e?`.

## Done when

`next` above checks as written, in both spellings, and `by read` compiles a function that uses `?`.

## From merged issues

- [[result-propagation-dependent-motives]]: If a `match` has a written result type and its branches use `?`, that type is about the value of the branches, not about the `Option` around it. The old parser refused the case and proposed a helper function.
