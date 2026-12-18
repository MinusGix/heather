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
([[rattle-x86-model-adoption]]) has 33 such names at the commit surveyed
(`Loc := List PAddr`, `Bytes := List (PAddr × Byte)`,
`Contents := Table PAddr Byte`, `PageEntry := Bits 64`, `Tlb := List Walk`,
…), each with functions the source calls with a dot: `loc.place v`,
`t.holds bytes`, `e.present`. The copy has to write `Loc::place(loc, v)` at
each such call. The meaning is unchanged, but the text is longer and no
longer reads like its source.

Declaring the members on the underlying type is the other way out, and is
what the copy does for `Bits n := BitVec n`, whose functions are operations
on words and are called thousands of times (`fn BitVec::lane`, called
`x.lane(8, i)`). It does not generalise: `place` is not an operation on
lists, two names for `Bits 128` may each want a member of the same name,
and one of the model's names (`slice`) is already a member of `BitVec` in
the standard library ([[member-clash-not-settled-by-import]]).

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

In the copy a member of an alias is called by path, under one
`// workaround: [[alias-members-not-dot-callable]]` marker at the head of
each file that declares one (the calls are too many to mark one by one;
`lib/x86/README.md` states the rule), so that a script can turn
`Loc::place(loc, v)` into `loc.place(v)` when this lands.
