---
title: namespace Bound<K: OrderedRing> { … }
status: closed
labels: [k1,frontend,syntax]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

`section<K: OrderedRing> { namespace Bound { … } }` indents everything twice, and it
is the usual case. A namespace could take the parameters itself:

```
namespace Bound<K: OrderedRing> { … }
namespace Deriv<K: OrderedField>({ d: K → Sort }) { … }
```

It means exactly what the two together mean.

Built on 2026-12-23. The algebra and calculus files use it. A parameter in braces or
angle brackets that a statement doesn't mention is left out of it.

Tracked in `docs/library/surface-plan.md`.
