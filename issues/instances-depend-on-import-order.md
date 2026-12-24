---
title: The order of two imports decides which instance is taken
status: closed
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

An operator that two modules link to different classes is refused at the import ([[k1-shared-name-follow-ups]]). For instances that would be too strict, since a module can want its own, or two of them
can be the same.

The same happens without any change of order. `import std::finite::orders` gives `BitVec` an instance of the class `Order`, which declares `<`. From then on `a < b` on words goes to that one, `omega` can't
read it, and a proof that was there before fails (`finite-orders-change-less-than-on-words`, on `claude/next`).

## Proposed rule

*Built on 2026-12-24. [The README of the modules](../crates/k1-modules/README.md#names) has the rule as it is now, which differs in a few places, see the log.*

**If several instances fit, they have to be equal by computing, or it's an error at the use that names both. If they are equal, the one from the oldest module is taken. A file's own instance comes before all others,
as its own names do.**

`import i7; import i9;` above then gives this (from the prototype). In the other order it is the same error, with the two names swapped:

    top.hthr:4:23: error: two instances fit here, `seven` from `i7` and `nine` from `i9`, and they differ
    theorem t(): use(3) = 9 { Refl() }
                          ^

To choose one, the file declares its own: `inst fn mine → C<Nat> { nine }`.

- **Oldest** means that the others' modules import it. So an import that is added later can turn a line into an error, but never into something else. If neither of two modules imports the other, the order can still decide
  which of two equal terms is written down, though not what it means.
- **A special instance doesn't beat a general one of another module**: `Show<Nat>` and `Show<A>` have to agree on `Nat`. Otherwise an import with the special one would change a line without a word. Inside
  one module it stays as it is: the more special one, then the last one. Whoever imports one of those has the others too.
- **Operators count as instances.** `<` can come from a class that declares it (`Order`) and from `Operator::Order`. Today the first always wins. With this rule they have to agree, and the older one is taken. For words
  that is the usual `<`, so the example with `omega` checks.
- **If the type isn't known**, as in `Add<?>`, and instances of two modules fit, that is an error too, instead of taking one, which would decide the type.

## The count

All of `lib/` on 2026-12-24 at eb94e6f04, 1,190 modules with 37,172 declarations and 486 instances. A build that tries all other instances after each search, also for the needs of an instance, said:

| Another instance fits as well | Declarations | |
|---|---:|---|
| and is equal by computing | 19 | `Compare::eq_test` and `Nat::eq_decide`, for `if x = y` on `Nat` |
| and differs | 27 | `Compare::eq_test` and `Decide::eq_dec`, for `if x = y` on `Bool`, in 12 modules of `finite`, `graph` and `data/map` (one was too long to compare) |
| in one module | 3 | `imp_dec` and `not_dec` for `¬p`, `Back::test` and `and_dec`. The rule leaves these alone |
| for an operator, from both kinds of classes | 42 | all equal by computing: `+` on `Multiset`, `*` and `<` on `Int`, `-` and `*` on `u64` |
| while the type isn't known | 7 | in 6 modules. None of them needs it: all check if this is an error |

In no place does a special instance win against a general one of another module.

So there is **one** conflict in the library, and it goes away where it comes from. `Compare<Bool>` compares ranks, and takes a detour to say whether two are equal:

```heather
inst fn Bool::compare → Compare<Bool> {
    let ranks: Compare<Bool> := Compare::along(Bool::rank, Bool::rank_injective, λ _ _ h => h);
    Compare {
        le_decide: ranks.le_decide,
        eq_decide: λ a b => Decide::eq_dec,      // as `if a = b` does it without this order
        compare: ranks.compare,
    }
}
```

With this change and nothing else, **all of `lib/` checks under the rule**, in a prototype of about 80 lines. So do the 490 tests of `elab-v2-arena`, `k1-modules` and `k1-corpus`. It takes 0.5 s of about 200 s CPU
time, too little to see in the total (three runs each, in turns).

## Other rules

- **Only the module of the class or of one of the types may declare an instance**, as in Rust. Then nobody could import something new for a type that they have. But 158 of the 486 instances are elsewhere, 105 of them about
  a declared type, such as all of `std::finite::orders`. Those are there because the class shouldn't have to import the type, nor the other way round.
- **One default for each type, and the others by name.** That needs a word for the default, and the question who may say it comes back: two modules could both do so. The oldest instance is already such a default, without a word.
- **Always an error if two fit**, equal or not. About 60 more declarations would need a change, and gain nothing.

## What it leaves open

- Two instances that do the same and differ in a proof are an error, because proofs of one statement aren't always equal here. That happens nowhere in `lib/` today.
- The prototype covers `+ - * / %` and comparisons. `-x`, the numbers `0` and `1`, `x⁻¹` and `xs[i]` need the same.
- `if` turns the error into "this proposition has no `Decide` instance". It should show the one above.

## Done when

Swapping two imports never changes what a program means, and one more import can only make a line an error. The example of `finite-orders-change-less-than-on-words` checks. The rule is in
`crates/k1-modules/README.md`, beside the one for names, and `docs/trust-base.md` no longer names this as a gap.

All of it holds, except for a `designation`, which is about [[x86-import-changes-number-operators]].

## Log

- 2026-12-24: counted, and proposed the rule above. Question 286 in [questions.md](../docs/questions.md). Nothing of it is built.
- 2026-12-24: built, before an answer to question 286. All of `lib/` checks (42,148 declarations in 1,361 files). Apart from `Compare` for five types, only `regalloc.hthr` changed: two lines that bridged two tests for `q = r` by hand are gone. The time is the same.
  Compared with the terms before, on the 19,373 declarations of `lib/std`: 17 say it with another instance, always the older `Decide` in place of the equal `Compare::eq_test`, and 39 have another proof.
  What came out differently than proposed:
  - The order of the imports has no influence at all, also not on which of two equal instances is written down. A module is older the fewer modules it rests on, and then by its name.
  - Instances that come with the type aren't compared, as those in one module aren't. Otherwise a proposition with a `Decide` of its own, such as `fn P(n: Nat) → Sort { n = 3 }`, couldn't have one
    beside `Nat::eq_decide`.
  - Two that differ in their proofs only are fine. This was one of the open points above.
  - A type's own subtraction and inverse go before the ones that are made of `-y` and `y⁻¹`, if whoever has those has the type's own too.
  - The proof that `0` is in range in `xs[0] + ys[0]` chose the instance of that `+`, before anything said which type it is. A tactic can't do this any more.
  - `x ^ n`, `U.get(u)` and `for` follow the rule too.
  - The count above only saw what `lib/` does. Trying `=`, `<` and `<=` on 19 types, with and without the orders, found four more conflicts like that of `Bool`: `if a = b` on words, lists, `Char` and `String`, which
    a program would have hit at once. Their `Compare` tests `=` as the type does without it now (`Compare::testing`), and `the_orders_change_no_comparison` in `crates/k1-cli/tests/meanings.rs` keeps it so.
- 2026-12-24: question 286 is answered: imports no longer change what a word means, and that stays. `a * b` for two types (`fn Matrix::mul as *`) follows the same rule now, since a second such function in another import changed what `3 * b` was.
