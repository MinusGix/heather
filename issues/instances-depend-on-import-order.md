---
title: The order of two imports decides which instance is taken
status: open
labels: [classes,modules]
area: language
created: 2026-12-24
updated: 2026-12-24
---

If a class has two instances that fit equally well, the one that comes last is taken, without a word. So the order of two `import` lines decides what a program means:

```heather
// base.hthr
import std::core;
class C<A> { c: A → Nat }
fn use<A: C>(a: A) → Nat { A.c(a) }

// i7.hthr
import self::base;
inst fn seven() → C<Nat> { C { c: λ x => 7 } }

// i9.hthr
import self::base;
inst fn nine() → C<Nat> { C { c: λ x => 9 } }
```

```heather
import std::core;
import self::base;
import self::i7;
import self::i9;
theorem t(): use(3) = 9 { Refl() }
```

This checks. With the last two imports swapped it doesn't, and `use(3) = 7` does. The formatter or a person who sorts the imports changes the meaning.

An operator that two modules link to different classes is refused at the import ([[k1-shared-name-follow-ups]]). For instances that would be too strict, since a module can want its own, or can prove that both
are the same. Things to settle:

- An instance of the module itself comes before imported ones. That seems right, as for names.
- Two imported ones that fit equally well: an error at the use that names both, unless they are the same term after computing. How many places in `lib/` that refuses isn't known, and has to be counted first.
- How to choose one, for instance with a local `inst`.

## Done when

Swapping two imports never changes what a program means, or the rule is written down with a reason.
