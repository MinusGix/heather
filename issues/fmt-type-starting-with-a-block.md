---
title: A type that starts with a block on its own line takes two passes to format
status: open
labels: [tooling,syntax]
area: language
created: 2026-12-23
updated: 2026-12-23
---

`heather fmt` changes its own output for this file:

```
theorem t(a: Nat):
{ let b = a; b } == a { let c = a; Refl() }
```

The first pass puts the `{` of the body on a line of its own, at the margin.
The second moves it to the end of `} == a` and indents the body once more.
After that nothing changes. `heather fmt --check` therefore fails on a file
that was just formatted.

Found in translated proofs (`lib/x86/Proofs/Encode/PutsOperand.hthr`,
`Sound.hthr`), which are formatted twice for now.
