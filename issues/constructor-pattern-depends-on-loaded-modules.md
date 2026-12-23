---
title: A pattern's meaning depends on constructor names in unrelated modules
status: open
labels: [k1,elaborator,diagnostics]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

A bare name in a nested pattern is a binder or a constructor. When the type of the field isn't known yet,
`field_constructor` in `crates/elab-v2-arena/src/nominal.rs` asks if *any* loaded family has a constructor
of that name, and if so gives

> ambiguous constructor pattern: specify the field type or rename the binder

So a file that checks can stop checking when an import of an import adds a constructor called `x` or `rest`, and the message
doesn't say which constructor it means. It came up in `lib/native/machine`, where a pattern worked until the
x86 model was loaded.

A small fix: name the constructor and its type in the message. A better one: look only at constructors that are in scope under that
name in this file.
