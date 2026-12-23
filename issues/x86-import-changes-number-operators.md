---
title: Importing the x86 model changes or breaks `*` and `/` in the importing file
status: open
labels: [k1,elaborator,x86]
area: language
milestone: [none]
created: 2026-12-23
updated: 2026-12-23
---

`lib/x86/Std` has its own instances of `Mul`, `Div` and `Mod` for `Nat`, `Int` and `BitVec`, beside those of
`std`. A file that imports both gets one of two surprises.

**No instance.** This is refused at `*`, and checks without the second import:

```heather
import std::num;
import x86::Init::Basic;
fn twice(n: Nat) → Nat { n * 2 }
```

**Another instance, without a word.** With `import x86::Std::BitVec;` added, `a / b` on `u32` in this file is
the x86 model's division, which goes through `Nat`. The function still checks, and then the compiler's reader refuses it with a message about building
a word one piece at a time:

```heather
import std::word;
import native::native;
import native::forms;
import x86::Std::BitVec;
fn half(a, b: u32, some: b != 0) → u32 { a / b }
fn half_native → Native(half) { by read }
```

So a function and its machine code can't be in one file. `lib/native/examples/machine.hthr` keeps the functions in other files.

Either the x86 instances aren't visible outside `lib/x86` (`import M hiding instances` has to be written by each importer today), or two
instances for one type are an error that names both.
