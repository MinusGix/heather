---
title: A printed type has its size in round brackets, also if it was declared in <…>
status: open
labels: [bug,elaborator,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A type says first what is in it and then its sizes, all in `<…>`: `Lanes<Bool, 4>` (`docs/style-guide.md`). A printed type puts the size outside:

```heather
import std::data::lanes::core;
theorem t(x: Lanes<Bool, 4>): Lanes::any(x) = true { ?a }
```

The context of `?a` has `x: Lanes<Bool>(4)`. The struct is declared as `struct Lanes<A, n: Nat>`, so the declaration says where `n` is written.

**What would be good:** an argument is printed where the declaration has its parameter. A printed type can then be pasted into a file that follows the style guide.
