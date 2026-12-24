---
title: Which axioms does this theorem rest on?
status: open
labels: [cli, trust, lost-in-cutover]
area: infrastructure
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

```heather
axiom bad: 1 = 2;
theorem uses: 1 = 2 { bad }
theorem fine: 1 = 1 { Refl() }
```

`heather check` ends with `axioms: bad`. That is about everything the file imports. It doesn't
say that `uses` rests on `bad` and `fine` doesn't. The old `heather axioms <name> <file>`
said it for one declaration, through all that it uses, and could write JSON.

`--deny-axioms` is enough for a library that has none. It isn't for someone who assumes something
on purpose, such as a model of hardware or a classical axiom, and then wants to say exactly which
results depend on it.

## Wanted

- For a named theorem, the axioms it rests on, directly or through others, and one path to each:
  `uses → bad`.
- "None" said clearly.
- Proofs count, not only statements. The cache leaves proofs closed, so this has to open them.
  `Offer` in `crates/k1-modules/src/receipt.rs` already treats modules with axioms apart.

The old tests to take over are `git show legacy-final-2026-12:crates/elab/tests/axiom_provenance.rs` (eight): a path through
several theorems, the shortest path and always the same one, an axiom that only an instance found by the checker uses, one
that a tactic brings in, and an axiom that is imported and not used.

## Done when

The command answers `bad` for `uses` and none for `fine`.
