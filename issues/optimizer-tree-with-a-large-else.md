---
title: Numbers that are far apart stay a row of tests, if there is much to do for all others
status: open
labels: [native, perf, optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-24
updated: 2026-12-24
---

[A row of tests on one word becomes a tree](../docs/native/compiler-design.md#one-word-against-many-numbers), but not here (`sparse` in [cases.hthr](../lib/native/examples/cases.hthr)):

```heather
if key == 10 { … } else if key == 20 { … } else if key == 30 { … } else if key == 40 { … } else { much }
```

Between any two of the numbers there are others, so in a tree the last `else` would be written five times. If it is more than 8 operations in all, the row stays. A program that looks at a byte of a text and handles `{`, `"`, `[` and a few more has this shape.

The last `else` should get a label, and every leaf jumps there. For one test the walk does that (`walk_apart` with its questions). For a row, the label has to be around all of the tests, and the last `else` is deep inside of them. *An idea:* a pass before the walk that writes the row as a block, whose second part is the last `else`. Its proof is about code alone, like the one of `with_choices`.

Two more things about trees:

- **The order of the source is lost.** If the first case is by far the most frequent, a row is better. The model of a processor can't know that, but a run could ([[optimizer-infers-from-a-processor-model]]).
- **`match` on a byte with numbers** is refused by the reader today ([[decimals-suffixes-and-word-patterns]]). Once it is read as a row of tests, it is a tree as well.

## Done when

`sparse` meets three tests at most, and its last `else` is written once.
