---
title: The editor finds the tests of a function in other files, too, and the documentation has them
status: open
labels: [editor, tooling]
area: language
milestone: [none]
created: 2026-12-25
updated: 2026-12-25
---

`test gcd(1071, 462) = 21;` is also an example of `gcd`. When one points at a function, the editor shows up to three tests that mention it, but only those from the file that declares it (`tests_of` in `crates/k1-lsp/src/nav.rs`).
It goes by the name, so in a file with two functions `len`, the tests of one are shown for the other as well.

What is missing:

- Tests in other files, as in a file with examples. The editor already reads all texts for "find references", and could look there.
- Documentation that is made from the library. There is none yet. When there is, each function should have its tests below it.
- `heather check` could say how many tests a file has. It counts them as declarations today.

## Done when

A test from another file is shown with its function, or somebody wrote down here why the ones beside it are enough.
