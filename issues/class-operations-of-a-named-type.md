---
title: Name an operation or a law of a class at a type that has an instance
status: closed
labels: [elaborator,classes,proofs]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

`A.get(a)` works if `A: Has` is a parameter. For a type that has an instance it doesn't, and neither does a call with a dot:

```heather
import std::core;
class Has<A> { get: A → Nat, same: ∀ a: A, get(a) = 0 }
struct U { n: Nat }
instance Has<U> { get := λ _ => 0, same := λ _ => Refl() }

theorem use(u: U): U.get(u) = 0 { U.same(u) }      // error: unknown observation or method
fn read(u: U) → Nat { u.get }                      // error: unknown field or method `get` on `U`
```

So a law at a concrete type needs a theorem with a name of its own, as `Disk::places` in `lib/std/world/drafts.hthr`, which the instance then repeats. And `text.write(b"…")` works only where the type is a parameter.

## Done when

`use` and `read` check. If `U` itself has something called `get`, that is meant.

Found while writing [lib/std/world](../lib/std/world), for [[effects-uniqueness-surface]].

## Log
- 2026-12-24: **Done.** `use` and `read` check, and `text.write(b"…")` lends a `text: &mut Text`. A theorem in the namespace of the class works too: `Has::twice<A: Has>` is `U.twice(u)`.
  - `U.get` is always the class's, since what `U` has itself is `U::get`. After the dot of a value, what the type has itself comes first.
  - If two classes with an instance at `U` have a `get`, the error names both. The classes behind `+` and `xs[i]` count only if no other has the name.
  - The tests are in `goals.hthr`, `goals.rs` and `lending.hthr` in `crates/k1-cli/tests`. `Disk::places` and four more theorems in `lib/std/world` are gone.
