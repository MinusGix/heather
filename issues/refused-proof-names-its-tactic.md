---
title: "A proof that the kernel refuses doesn't say which tactic made it"
status: open
labels: [tactics,diagnostics]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

If `ground` makes a wrong proof inside of a larger one, `heather check` says "K1 rejected declaration" and underlines the whole theorem:

```
examples/one.hthr:46:77: error: K1 rejected declaration
    theorem contains_iff({ t, word: Text }): t.contains(word) ↔ t.Has(word) {
                                                                            ^
```

It is a mistake in the tactic and not in the theorem, and nothing says so. One looks for it everywhere else. When the tactic call is the whole proof, at least the right place is underlined.

What would do: when the kernel refuses a declaration, check the proof of each tactic call in it alone, against the goal that it was for. The first one that is refused is the one to name:

```
error: the kernel refuses the proof that `ground` made. That is a mistake in `ground`, not in your theorem
```

It costs nothing for what checks. [[ground-proof-that-the-kernel-refuses]] and [[ground-gives-a-proof-that-the-kernel-refuses]] were two such proofs, and I met four more while teaching `ground` about `∃`.

## Done when

A refused proof by a tactic names the tactic and underlines its call.
