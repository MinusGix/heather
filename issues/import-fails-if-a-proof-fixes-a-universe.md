---
title: A module can't be imported if a proof fixes a universe that its statement leaves open
status: closed
labels: [modules,elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A theorem that checks can make its module impossible to import. It happens when the statement leaves a universe open and only the proof fixes it.

```heather
// same.hthr
import std::core;
class Operation<F, X> { call: &mut F → X → Bool }
struct Alike<X, F: Operation<X>, G: Operation<X>>(f: F, g: G) { same: F → G → Sort }
theorem alike<X, F: Operation<X>>(f: F): Alike::<X, F, F>(f, f) { Alike { same: λ c f => c = f } }
```

```heather
// use.hthr
import self::same;
import std::core;
import std::num;
import std::data::list::list;
import std::data::list::facts;

fn halves<A>(xs: List<A>) → List<A> decreases len(xs) {
    if len(xs) < 2 { xs } else { halves(drop(xs, len(xs) / 2)) }
}
```

`heather check same.hthr` passes. `heather check use.hthr` prints, without a place in a file:

    error: cannot build module: ("import changed during replay", Symbol { module: "same", name: "alike" })

**Cause.** `same: F → G → Sort` puts `c = f` into the lowest universe, and with it `F`. The statement alone would allow `F` in any universe. The check of `same.hthr`
solves the statement together with the proof and stores one universe parameter. The replay for `use.hthr` elaborates the statement alone and gets two. I saw this by
printing both types in `compare` (`crates/k1-modules/src/lib.rs`). Not every importer replays: without `halves`, or with `halves` and `take` in place of `drop`, `use.hthr` checks.

**Way out for now.** Fix the universe in the statement, for example with `class Operation<F: Type, X: Type>`. `lib/std/cost/operation.hthr` does that. A sweep over the 446
modules of `lib/std` on 2026-12-24, each imported by a file with `halves`, found no other case. That isn't a proof that there is none: a theorem in `merge_sort.hthr` passed the sweep and failed for an importer that
also imports `std::finite::sorted`.

## Done when

`use.hthr` checks. Either the universes of a statement are settled before its proof is read, and `alike` is refused where it's written, with the universe in the message.
Or the replay takes the stored parameters. Also see [[instance-named-as-a-field]] and [[replay-refuses-a-local-family]], which end in the same message.

## Log

- 2026-12-24: Repaired by 4cb9d5e2c on `claude/next`, "A theorem with a class parameter keeps its proof when an import is loaded again". It found the same cause, and its test is `a_proof_that_narrows_a_bound_hides_no_error`. I tried `same.hthr` and `use.hthr` on `claude/next` at c0f470174, and both check. On `master` (4ca446c0e) `use.hthr` is still refused, until that branch arrives there.

  An importer loads its imports a second time when it can't be checked with only those that it reads, for example after an error of its own. So a file with a mistake is a better test than `halves`. That is why my sweep missed `merge_sort_counted`.

  Operations can go back to any universe then. With `class Operation<F, X, Y>` all 14 files of `lib/std/cost` check on `claude/next`, and a file that imports one of them and has a mistake gets its own error, 14 times out of 14. On `master` the same test fails for `merge_sort`.
- 2026-12-24: The repair is on `master`, and `lib/std/cost` checks there without `: Type`. The library keeps it all the same, for another reason: [[small-kernel-copies-bodies-with-a-universe]].
