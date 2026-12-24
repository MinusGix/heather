---
title: A constant whose type is found from its value
status: open
labels: [elaboration, lost-in-cutover]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A constant needs its type, also where the value says it:

```heather
import std::num;
def limit = 3;
```

```
error: unsolved hole (its type is not known here)
```

`def limit: Nat = 3;` works. So does `let limit = 3;` inside a function. The old checker took both, and
`docs/kernel/k1-language-cut-list.md` keeps the form. For a table or a function the type is as long as the value.

- The type is the one that the value has on its own. A number alone is a `Nat`.
- `heather check` could print the type that was found, as an editor would on the name.
- For a `fn` or a `theorem` the types stay written.

The parser gives a hole for the type (`Surface::InferredDef`). The elaborator has to infer the value first, where it now checks it
against the hole.

## Done when

`def limit = 3;` and `def primes = [2, 3, 5];` check.
