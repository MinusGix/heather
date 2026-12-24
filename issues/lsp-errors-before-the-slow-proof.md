---
title: heather lsp: errors above a slow proof come only after it
status: open
labels: [editor,lsp,performance]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`heather lsp` publishes the errors of a file when the whole check is done. In
`lib/native/machine/divide.hthr` the kernel needs several seconds each for two
proofs, so an edit above them is answered after 5 to 9 s, although the edited
declaration is checked in a few milliseconds. Below them it takes 0.03 to 0.2 s.

Most files don't have this: the errors of `lib/std` files come 25 to 200 ms after
a key, wherever the edit is.

Two ways, and the first is enough for typing:

- Publish early. If a check takes longer than about 300 ms, send the errors up to
  the present declaration, with the old ones after it moved along. A test or a
  client that waits for the first answer then needs a sign that it is the last.
  [One test](lsp-timeout-test-fails-on-a-busy-machine.md) has this problem today.
- Don't check again what can't have changed. A proof whose statement, text and
  used declarations are the same is still right. `Walk::check` in
  `crates/k1-modules/src/editor.rs` only knows "nothing after this proof can
  depend on it". The constants of the last checked term would say more, but their
  numbers move when a declaration is added above.
