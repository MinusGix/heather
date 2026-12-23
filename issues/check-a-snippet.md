---
title: Check a line of Heather without making a file
status: open
labels: [cli, ergonomics, lost-in-cutover]
area: infrastructure
milestone: [[none]]
created: 2026-12-23
updated: 2026-12-23
---

Trying something small needs a file, a folder and a clean-up. The old command took the text itself:

```text
heather check -e 'theorem t(): append([1], [2]) = [1, 2] { Refl() }' --import std::data
echo 'theorem t: 1 = 1 { Refl() }' | heather check -
```

Today both are refused: `unknown option -`. Naming `/dev/stdin` fails as well, because a file
is resolved to a path first.

## Wanted

- `-e TEXT`, and `-` for standard input. Errors name the source `<-e>` or `<stdin>` and show the line.
- `--import a, b` in front of the text, or a small usual set of imports.
- In a project the text sees the project's modules. It uses the project's cache for its imports and leaves
  nothing there itself.

People and agents would use it to test one lemma or tactic, and documents could have their
examples checked this way.
