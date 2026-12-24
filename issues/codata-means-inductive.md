---
title: codata is accepted and declares an inductive type
status: closed
labels: [bug, codata, elaborator, lost-in-cutover]
area: language
created: 2026-12-24
updated: 2026-12-24
---

`codata` declares an ordinary inductive type, with no message. Someone who writes it wants infinite values and gets a type with no values at all. This checks today:

```heather
import std::core;
codata Stream<A> { Cons(head: A, tail: Stream<A>) }
theorem none<A>(s: Stream<A>): Empty { match s { Cons(_, t) with (ih) => ih } }
```

In the previous toolchain `Stream<A>` had infinite values, and `none` was refused. The kernel accepts nothing wrong here: the declaration it gets is inductive. But every theorem about such a type says something else than its reader thinks.

The parser keeps the word (`Surface::Codata` in `crates/syntax-v2/src/parser.rs`), and the elaborator never looks at it. The type that works today is written `coinductive`, by its observations:

```heather
import std::core;
import std::num;
coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
fn nats(n: Nat) → Stream(Nat) { corec Stream n { head => |n: Nat| n, tail => |n: Nat| n + 1 } }
```

## Wanted

1. At once: refuse `codata` with a message that points to `coinductive`.
2. Later: give it its old meaning, see [[codata-up-to-friends-round-2]].

## Done when

The first example is refused with a message that names `codata`, or `none` is refused because `Stream<A>` is coinductive.

## Log

- 2026-12-24: Closed: refused since b602307ba, "`codata` is not supported. Write `coinductive`, which has fields instead of constructors".
  `crates/k1-cli/tests/unread_syntax.rs` has the test. What is missing for the old meaning (a self-call under a constructor, `match` on such a
  value, types with several constructors) is in [[codata-up-to-friends-round-2]] and [[coinductive-tree-types]].
