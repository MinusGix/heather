---
title: namespace Bound<K: OrderedRing> { … }
status: open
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

It means exactly what the two together mean today.

Tracked in `docs/library/surface-plan.md`.
