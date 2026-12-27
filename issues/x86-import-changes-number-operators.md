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
fn half::native → Native(half) { by read }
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

Since [[instances-depend-on-import-order]], two instances of different modules are an error at the use if they don't compute to the same. What is left (checked 2026-12-24):

- A `designation` goes before all instances and isn't compared with them. The x86 model exports 13, so `n * 2` still has no instance beside `x86::Init::Basic`, and `a / b` on `u32` still is the model's division,
  without a word. `both_firsts` in `lib/native/examples/machine.hthr` adds its bytes with the model's `+`.
- In one file or one module, the last of two instances is still taken.

## Done when

The first file is refused, and the two others check.

## From merged issues

- [[inherited-field-override-owes-conversion]]: The same through a child class (checked 2026-12-24). With `class Op1<A> { op1: A → A }` and `class Op2<A> extends Op1<A> { extra: A }`, the instances `Op1<Nat> { op1 := |n| n }` and `Op2<Nat> { op1 := |n| n + 1, extra := 0 }` are both accepted. Then `fn via1<A: Op1>(a: A) → A { a.op1() }` gives 3 for 3, and `fn via2<A: Op2>(a: A) → A { via1(a) }` gives 4. The old checker asked that a field given again computes to the value of the parent. For a law that asks too much, since two proofs are rarely the same term, so it should be asked for data only. A child instance that leaves the parent fields out takes them from the parent instance, and that works.

## Log

- 2026-12-27: All 13 `designation`s and duplicate arithmetic/bitwise/logic operator classes and instances were removed from `lib/x86/Init/Basic.hthr` and `lib/x86/Std/{Nat,Int,BitVec}.hthr`; `lib/x86` now uses `std`'s `Operator::*` directly, so importing `x86::Init::Basic` or `x86::Std::BitVec` no longer hijacks `+`, `-`, `*`, `/`, `%`, bitwise, or boolean operators. What remains in this issue is checking duplicate instances in one file/module and inherited-field overrides.
- 2026-12-24: It happens without any import in the program too: what `heather build` loads for itself counts. `lib/x86/Thread/Proceeds.hthr` had one import more, five modules away from an instance of `DecEq` for lists, and then a precondition `xs == [1, 2]` in a compiled program could be decided, where the program had never imported that. `preconditions_are_tested_before_anything_else` noticed, since the message was another one. The import is gone, and nothing keeps the next one out.
