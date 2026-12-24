---
title: A function `Type::name` silently hides the constructor of the same name
status: open
labels: [elaborator,names]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-24
---

`Move::extend` can mean the constructor `extend` of `Move`, or a function `extend` in some
module's `namespace Move`. The function wins without a word, even when it comes from a module
that the file doesn't import itself. The library's rule for two functions is that an ambiguous
name is an error where it is used, and this case should follow it.

`import x86::Syntax::General::{ Move };` doesn't help, although it selects the constructors too.
The full path `x86::Syntax::General::Move::extend` does.

Found with `lib/x86`, where the encoder has a function for each of several constructors. In a test
the wrong meaning gave a type mismatch. If the types agreed, nothing would be reported.

The lookup is in `crates/elab-v2-arena/src/surface.rs`, where `owned_constructor` is only asked
after `lookup` and `call_head` find nothing.

## Log

- 2026-12-24: An instance `Counting::judge` for a struct with a field `judge` is accepted too, and breaks the import: [[instance-named-as-a-field]].
