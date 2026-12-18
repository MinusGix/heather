---
title: A member declared on a type alias cannot be called with a dot
status: open
labels: [frontend,elaboration,ergonomics]
area: language
created: 2026-12-18
updated: 2026-12-18
---

A member declared on a type alias cannot be called with a dot.

```
import bitvec;
import bitvec_resize;

def Bits: Nat → Type = BitVec;

fn Bits::lane({n: Nat}, self x: Bits(n), w, i: Nat) → Bits(w) { (x >> (w * i)).resize(w) }

fn second_byte(x: Bits(64)) → Bits(8) { x.lane(8, 1) }
```

```
error[resolve/unbound]: unbound name `lane`
```

`Bits::lane(x, 8, 1)` elaborates. The declaration `fn Bits::lane` is
accepted, so the alias is a legal owner of members; it is the lookup from a
receiver whose type is (by unfolding) `BitVec(n)` that does not find them.

## Why it matters

A library commonly gives a general type a name for its own domain and hangs
its vocabulary on that name. The x86-64 model copied from Rattle
([[rattle-x86-model-adoption]]) does this with `Bits n := BitVec n`: every
operation on machine words is `Bits.slice`, `Bits.zext`, `Bits.lane`, and
its text calls them with a dot throughout (`x.lane 8 i`, `v.zext 64`). The
copy has to write `Bits::lane(x, 8, i)` at each such call. The meaning is
unchanged, but the text is longer and no longer reads like its source.

Declaring the members on `BitVec` itself is not a way out: it would put a
client library's names among the standard library's, where some already
mean something else (`BitVec::bit_at` beside the model's `bit`, `msb`).

## What is wanted

Decide which of these holds and make the other an error at the declaration:

1. A member declared on an alias is found from a receiver whose type is the
   alias as written (`x: Bits(64)`), by the name the type was written with
   before unfolding. Simple to explain, but an inferred type that has lost
   the alias loses the members.
2. An alias may not own members (`fn Bits::lane` is refused, with a message
   that says to declare a distinct type or to call by path).

Today's behaviour is between the two: the declaration is accepted and then
cannot be used the way a member is used.

## Until then

The copy calls these functions by path, under one
`// workaround: [[alias-members-not-dot-callable]]` marker at the head of
`lib/x86/base/bits.hthr` (the calls themselves are too many to mark one by
one; the README of the copy states the rule).
