---
title: "`=` inside a lambda inside parentheses in a `let` type annotation fails to parse"
status: closed
labels: [frontend,syntax,parser,ergonomics]
area: language
created: 2026-11-30
updated: 2026-12-24
---

Writing an equality inside a lambda inside parentheses in a `let` type
annotation fails to parse:

```heather
let ex: Exists<Nat>(λ a => a = 0) = Exists(0, refl);
```

```
error: parse error: expected `)`, found Eq
```

Adding redundant inner parentheses makes it parse:

```heather
let ex: Exists<Nat>(λ a => (a = 0)) = Exists(0, refl);
```

The same equality parses bare in a `theorem` return type and in `fn`
signatures, and bare top-level relations in `let` annotations already parse
since [[annotated-let-swallows-the-equals]] and
[[annotated-let-relation-needs-parentheses]].

Hit repeatedly while writing `lib/lang/ownership/sound_back.hthr` (e.g.,
`let ex_old: Exists<Dyn(tys)>(λ old => (renv_lvl(tys, m.env, l)).v = Plain(old)) = ...`).

## What would fix it

Lift the `no_eq` restriction inside nested parentheses `( ... )` when parsing
a `let` / `have` type annotation — an `=` inside parentheses cannot be the
`let` statement's own `=`.

## Done when

`let ex: Exists<Nat>(λ a => a = 0) = Exists(0, refl);` and `have ex: Exists<Nat>(λ a => a = 0) = Exists(0, refl);` parse and check without inner parentheses, with a parser test.

## Log

- 2026-12-24: Closed: done. An `=` in the type of a `let` or `have` inside a lambda in parentheses is read as an equation. Tried on 2026-12-24 with the current checker: the example checks. Parser: crates/syntax-v2/src/parser.rs
