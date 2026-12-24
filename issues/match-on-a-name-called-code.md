---
title: A match on a variable called code can't have generalizing
status: open
labels: [parser,syntax]
area: language
created: 2026-12-22
updated: 2026-12-24
---

    import std::num;
    fn plus(code, x: Nat) → Nat {
        match code generalizing (x) {
            Zero => x,
            Succ(k) => plus(k, Succ(x))
        }
    }

    3:16: error: unknown name `generalizing`

With any other name for `code` it checks. After `match`, the parser takes the word `code` as a keyword when a
name follows, unless that name is `as` (`crates/syntax-v2/src/parser.rs`, the `Match` case).
`generalizing` is a name to it, so it has to be left out too.

## Log

- 2026-12-24: The message is now that `code` is not supported. The cause is the same.
