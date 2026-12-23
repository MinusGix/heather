---
title: section shares its parameters again
status: open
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

- [ ] Parameters reach every declaration, for `namespace` blocks inside too.
- [ ] `{ d: K → Sort }` can be a section parameter.

Tracked in `docs/library/surface-plan.md`.
