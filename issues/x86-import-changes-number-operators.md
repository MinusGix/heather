---
title: Two instances for one type are accepted, and an import changes which one is used
status: open
labels: [k1,elaborator,x86]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-24
---

A class should have one instance for a type. Two are accepted without a word, and the search takes one of them:

```heather
import std::core;
class A1<T> { mk: T → T }
instance A1<Nat> { mk := λ n => n }
instance A1<Nat> { mk := λ n => Succ(n) }
```

Then the same program means something else after an import. It happens with the x86 model, which has its own `*`, `/` and
`%` for `Nat`, `Int` and words.

**No instance.** This is refused at `*`, and checks without the second import:

```heather
import std::num;
import x86::Init::Basic;
fn twice(n: Nat) → Nat { n * 2 }
```

**Another instance, without a word.** With `import x86::Std::BitVec;` added, `a / b` on `u32` in this file is
the x86 model's division, which goes through `Nat`. The function still checks, and then the compiler's reader
refuses it with a message about building a word one piece at a time:

```heather
import std::word;
import native::native;
import native::forms;
import x86::Std::BitVec;
fn half(a, b: u32, some: b != 0) → u32 { a / b }
fn half_native → Native(half) { by read }
```

So a function and its machine code can't be in one file. `lib/native/examples/machine.hthr` keeps the functions in other files.

## Wanted

- Two instances that fit the same goal are an error that names both and their modules. At the declaration if both are in sight
  there, and otherwise at the use.
- To compare them, take the types apart. `C<Option<T>>` and `C<Option<Nat>>` overlap, `C<Nat>` and `C<Bool>` don't, and the names of
  the parameters don't matter. The old checker compared printed text, which was only right for simple types. An
  instance found by its operation, `Monoid<A>(op)`, overlaps only for the same `op`.
- The x86 model's instances aren't visible outside `lib/x86`, or are the same as those of `std`.

`import M hiding instances` exists, but each importer has to know that it is needed.

## Done when

The first file is refused, and the two others check.
