---
title: Two bounds with a shared parent give two unrelated operations
status: open
labels: [traits, frontend, lost-in-cutover]
area: language
created: 2026-10-31
updated: 2026-12-24
milestone: [none]
---

A theorem with two class bounds gets two instances. If both classes extend the same third class, there are
two unrelated `+` for one type, and nothing says so:

```heather
import std::core;
class P0<A> { op as +: A → A → A }
class P1<A> extends P0<A> { z: A, l: (x: A) → x + z = x }
class P2<A> extends P0<A> { w: A, r: (x, y: A) → x + y = y + x }
theorem t<K: P1 + P2>(a: K): a + K.z = a { K.l(a) }
```

```
error: type mismatch
expected: a + K.z == a
   found: a + K.z == a
```

The `+` of the statement comes from one bound, and that of the law from the other. They print the same.
The old checker made one class out of the two bounds, so `t` was fine there.

The library avoids it by a rule: a part *needs* what it is about, `class Distrib<A: Setoid + Add + Mul>`, and
only a whole structure extends ([algebra-hierarchy-design.md](../docs/library/algebra-hierarchy-design.md)).
With `K: CommRing + Order` the order uses the ring's `≈`. A class that *extends* two such classes is refused, with a message
that says to need the shared one instead. A theorem with two such bounds isn't.

## Wanted

- `<K: P1 + P2>` with a shared parent gives the same error as `extends P1<A>, P2<A>`. It names the shared class and says
  what to write instead.
- When two sides print the same and differ, the message says in what: here, which bound each `+` comes from.

Making one instance out of two bounds, as before, isn't needed for that. The old way cost a lot, and two files could each
make up the same class.

## Done when

`t` is refused at its bounds with a message that a reader can act on.

The text before the move to K1: `git show legacy-final-2026-12:issues/merged-constraint-class-identity.md`.
