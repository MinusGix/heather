---
title: The message about a missing Decide should name the import that has it
status: open
labels: [diagnostics,elaborator]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::num;
fn pick(a, b: Nat) → Nat { if a < b { a } else { b } }
```

> error: this proposition has no `Decide` instance, so it can't be tested: a < b

It has one, in another module. With `import std::core;` this checks. The message sends one to write an instance that exists.

It should name the import, as the messages for `∣` and `⟨a, b⟩` do. Or `std::num` brings it, since whoever compares numbers wants to test them.
