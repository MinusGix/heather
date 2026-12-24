---
title: A module can't be imported if a proof fixes a universe that its statement leaves open
status: open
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
