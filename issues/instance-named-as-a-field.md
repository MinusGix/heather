---
title: An instance named as a field of its type breaks every import of the file
status: open
labels: [bug,modules,names]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A file that checks can't be imported if an instance has the name of a field of its type:

```heather
// counting.hthr
import std::core;
class Judge<J, A> { before: &mut J → A → Bool }
struct Good<J: Judge<Nat>>(spent: J → Nat) { each: ∀ j: J, spent(j) = spent(j) }
struct Counting<J> { judge: J, asked: Nat }
inst fn Counting::judge<J: Judge<Nat>>() → Judge<Counting<J>, Nat> {
    Judge::mk(λ c x => { let answer = J.before(c.judge, x); (answer.fst, Counting { judge: answer.snd, asked: Succ(c.asked) }) })
}
theorem Counting::good<J: Judge<Nat>>(): Good::<Counting<J>>(λ c => c.asked) { Good { each: λ c => Refl() } }
```

```heather
// use.hthr
import self::counting;
import std::core;
theorem used<J: Judge<Nat>>(): Good::<Counting<J>>(λ c => c.asked) { Counting::good() }
```

`heather check counting.hthr` passes. `heather check use.hthr` prints, without a place in a file:

    error: cannot build module: ("import changed during replay", Symbol { module: "counting", name: "Counting::good" })

It checks after renaming either of the two: the instance to `counting_judge`, or the field to `inner`. So `Counting::judge` seems to mean the field in one of
the two places and the instance in the other.

The error comes from `compare` in `crates/k1-modules/src/lib.rs`, which only finds the difference. Either the name is refused where it is declared, or both keep
their meaning through an import. [[constructor-hidden-by-function]] and [[constructors-shadow-functions]] are about the same kind of clash.

It came up with the first version of `lib/std/cost/operation.hthr`. The message names a theorem that is fine, so it took a while to find.

## Log

- 2026-12-24: Still there on `claude/next` at c0f470174, which has 4cb9d5e2c. So the cause is another one than in [[import-fails-if-a-proof-fixes-a-universe]].
