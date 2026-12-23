---
title: section shares its parameters again
status: closed
labels: [k1,elaborator]
area: language
milestone: [none]
created: 2026-12-22
updated: 2026-12-22
---

`section<K: OrderedField>(d: K → Sort) { … }` parses and formats, and then the
parameters are ignored: `unknown name`.

The rule is in `docs/language/sections-design.md`: the parameters are put
in front of every declaration inside, as if written there, and a parameter that
a declaration cannot determine is an error at that declaration. It was built
for the previous toolchain, where the library had 91 sections.

- [x] Parameters reach every declaration, for `namespace` blocks inside too.
- [x] `{ d: K → Sort }` can be a section parameter.

`Ast::splice_sections` (`crates/syntax-v2/src/section.rs`) writes the
parameters out after parsing, so the formatter still sees the section. `fn`,
`theorem` and `instance` can be inside.

Tracked in `docs/library/surface-plan.md`.
