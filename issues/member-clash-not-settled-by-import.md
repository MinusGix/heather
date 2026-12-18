---
title: A member declared in two modules cannot be chosen in an import, and the error suggests one that does not parse
status: open
labels: [frontend,modules,diagnostics,ergonomics]
area: language
created: 2026-12-18
updated: 2026-12-18
---

Two modules may each declare a member of the same name on one type. A call
with a dot is then refused, which is right, but the remedy the error names
does not parse, and no import form settles the choice.

```
// e1.hthr
import bitvec;
import bitvec_resize;
fn BitVec::slice({n: Nat}, self x: BitVec(n), lo, len: Nat) → BitVec(len) { (x >> lo).resize(len) }
```

```
// e2.hthr
import bitvec;
import e1;
fn third_byte(x: BitVec(64)) → BitVec(8) { x.slice(16, 8) }
```

```
error[elab/unclassified]: `BitVec::slice` is ambiguous: it is declared in `bitvec` and `e1` — qualify it (`bitvec::BitVec::slice`) or list it in the import (`import bitvec::{BitVec::slice};`)
```

Following the second suggestion:

```
error[parse/syntax]: parse error: `BitVec::slice` is a qualified name, which can only refer to something declared elsewhere — it cannot be a name in the import list
```

`docs/language/modules.md` §6.2 says the same of listed imports ("bare
identifiers only — no `T::x` in import lists"), so the diagnostic promises
what the language does not have.

## Why it matters

A library with a vocabulary of its own for a standard type declares members
on that type, as the standard library's own modules do (13 `BitVec::`
members and 226 `List::` members are declared outside the modules of their
types). The copy of Rattle's x86-64 model ([[rattle-x86-model-adoption]])
has a `slice` on words that the source calls with a dot in 232 places; the
standard library has a `BitVec::slice` of another shape. Every module of the
model needs the standard library's word operations and the model's, so every
`x.slice(lo, len)` in it would be ambiguous, and there is no way to say once,
per module, which is meant. Qualifying each call
(`x86::base::bits::BitVec::slice(x, lo, len)`) is not a way to write a
model.

## What is wanted

One of:

1. `import m::{T::member};` as the error already suggests: a listed member
   wins over an unlisted one, by the rule listed names already follow.
2. Arity and types narrow the candidates before the call is called
   ambiguous (the two `slice`s here cannot both type-check at any call), as
   the two licensed exceptions of §6.2 already do for types and
   constructors.

Either way the diagnostic should name only remedies that parse.

## Until then

The copy declares its `slice` on its alias `Bits` and calls it by path,
`Bits::slice(x, lo, len)`, under a
`// workaround: [[member-clash-not-settled-by-import]]` marker at the
declaration (`lib/x86/base/bits.hthr`).
