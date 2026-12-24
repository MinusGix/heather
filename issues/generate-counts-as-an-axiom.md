---
title: --deny-axioms refuses every file with generate
status: open
labels: [metaprogramming,cli,bug]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

This file is refused, though it has no axiom:

```heather
inductive Color { red, blue }
generate decidable_eq(Color);
```

```
$ heather check --deny-axioms color.hthr
axioms: decidable_eq
--deny-axioms: forbidden axioms: decidable_eq
```

`generate` is parsed as an `Item::Axiom` with a mark, and `Declared::of` in `crates/k1-modules/src/lib.rs` counts every `Item::Axiom`. `derive_wire::request` is what tells them apart. The kernel does check
the generated term, so only the count is wrong. It has the wrong name too: `decidable_eq` instead of `Color::decidable_eq`.

So nobody can use `generate` in a file that is checked with `--deny-axioms`, and `lib/` is. Nothing in `lib/` uses it today. Seen on 2026-12-24 (c989ad728).

## Done when

The file above passes with `--deny-axioms`, and one with a real axiom next to a `generate` still names that axiom only.
