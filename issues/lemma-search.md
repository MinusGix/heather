---
title: "Search the library by statement: heather search and exact?"
status: open
labels: [tactics,tooling]
area: tactics
milestone: [none]
created: 2026-10-27
updated: 2026-12-24
---

Finding a theorem means `grep` over `lib/` and guessing its name. People and agents therefore prove things again that the library has.
You know what the theorem should say, not what it is called.

```heather
theorem t(a, b, c: Nat, h: a <= b): a * c <= b * c { by exact? }
// wanted: Nat::mul_le_mono_r(c, a, b, h)   lib/std/num/nat.hthr:794
```

`exact?` isn't read today, and `heather` has no `search`. The old toolchain had neither.

## Wanted

1. **`heather search '?x * ?z <= ?y * ?z'`** lists theorems whose conclusion fits, with module and line, and the import that is missing.
   `?x` stands for anything. It also finds by the names used in the statement: "about `len` and `append`".
2. **`by exact?`** tries the theorems that fit the goal, fills their premises from scope and prints the line to write instead. It is
   an error to leave it in a file. `apply?` lists what would remain to be proved.
3. **The order of the results**: first those whose premises are all in scope, then those with few open premises. Say which are open. Never hide
   one because it needs an axiom; say so.
4. **Many in, few out**: give `ground` a whole group of theorems and get back the short list that it needed ([[automation-lemma-registries]]).

An index comes from the cached modules (`--cache`), sorted by the outermost operation and its type, so that nothing is checked again. A result has to
be usable in the file as it is found: through the same lookup as names in a program. Results as data for agents: [[json-diagnostics]].

The text before the move to K1: `git show legacy-final-2026-12:issues/lemma-search.md`.

## From merged issues

- [[lemma-selection-and-search]]: Keep a record of which goal was closed by which theorems, if it costs nothing: it is data for choosing theorems later and can't be made up afterwards.
