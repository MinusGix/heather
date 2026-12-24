---
title: Write tactics in Heather
status: open
labels: [metaprogramming, elaboration, design, lost-in-cutover]
area: tactics
milestone: [tac-host-interface]
created: 2026-09-07
updated: 2026-12-24
---

A tactic can be an ordinary function in Heather. The kernel checks the proof that it returns, so nobody has to trust it. A little of
this works today. This file checks, and `m` picks the argument that fits the goal, in either order:

```heather
import std::core; import std::num; import std::data;
import std::tactic::core::reflect_kit; import std::tactic::core::requests;

fn m → Tac<Expr> {
    Ask<Expr>(Infer(Hd(1)), λ (o: Option<Nat>) => match o {
        Some(t) => Ask<Expr>(MatchConclusion(t, 0), λ (o: Option<TypedSlots>) => match o {
            Some(_) => Pure(Hd(1)),
            None => Pure(Hd(2)),
        }),
        None => Pure(Hd(2)),
    })
}
register tactic m;
theorem t(a, b: Nat, q: a = b, p: a = a): a = b { by m(p, q) }
```

`Hd(0)` is the goal and `Hd(1)`, `Hd(2)`, … are the arguments of the call. `crates/k1-modules/README.md` describes it ("Imported tactics"), and no
file in `lib` uses it. The old library had 117 files of tactics built on this idea. As long as it only does toys, every tactic that comes
back is more Rust.

## What is missing

| Need | Today |
|---|---|
| the facts in scope | only what the call passes. `by m()` gives "out-of-scope handle" |
| a tactic with a parameter, `fn m(k: Nat) → Tac<Expr>` | "expected tactic program or equality lemma" |
| naming a theorem or a type | a global is a number, `Global(id)`. The old one had `name_of(append_nil)`, checked when the tactic is compiled |
| patterns for terms: "is the goal `x + y <= z`?" | taken apart by hand. The old one had `match_pat` and `quote_pat` |
| tables that modules fill: `registered(T)` | none. The old `mono`, `cast` and `sets` read theirs from there |
| splitting into cases, calling `omega`, `ring` or the SAT solver, finding an instance | no request for it. Rust answers 19 kinds, the old one 53 |
| the 19 kinds themselves | the library's file declares 9 of them, without `Snapshot`, which reads a whole term at once |
| size of the work | 64 requests in one call. The old limit was 10,000 |
| `x <- a; y` for `Tac`, and `first`, `try`, `repeat`, `intro`, `assumption` | only `bind` and a few helpers in `lib/std/tactic/core` |
| messages | "live tactic: Mismatch". `Fail` takes one of nine fixed reasons and no text |
| fields of a record that the tactic holds | not possible, also in the old one: it needed one theorem for each field |

## The design

[Tactics written in Heather](../docs/metaprogramming/tactics-in-heather-design.md) compares six ways on the same problems and proposes one (2026-12-24, question 280 in `docs/questions.md`): a tactic is a function
whose type says that its answer is right, and requests like the ones here, with typed answers, are for the goals that no small language covers. Nothing should be added to `Tac<Expr>` before that is decided.
Design 6 was chosen, and the way without requests is there: `by name` for any theorem, instances that read a term, `by compute`, and `OrSay` for the message (`crates/k1-cli/tests/by_name.hthr` has two solvers).
Two more things found on the way: a tactic that calls `fail` gives "expected natural number", whatever the reason (`fn never → Tac<Expr> { fail<Expr>(NotRecord) }`). And a small tactic for `and` proves `(p ∧ q) ∧ r`, but
ends with "live tactic: Fuel" on `r ∧ (r ∧ r)` (`examples/tactics-sketch/today.hthr`).
Smaller ones, both repaired: [[instances-for-function-types]] and [[ambiguous-name-changes-an-import]].

## First step

Write one real tactic this way and see what it needs: `sets`, or `mono` ([[mono-failure-under-upcast-cost]]), whose proved parts are in
`lib/std/tactic`. Then a page in the book with the example above. `lib/std/tactic/README.md` lists five blockers from the time of the move.
The first, running a registered program, is solved.

Generators of declarations need the same view of a program: [[generators-in-the-language]].
Old design: `docs/metaprogramming/host-elaboration-interface-design.md`.

The text before the move to K1: `git show legacy-final-2026-12:issues/host-elaboration-interface.md`.

## From merged issues

- [[tactic-host-record-fields]]: A third gap of the old host: when a hole is solved, its type has to be compared with the solution's type, or a hole that occurs only in types stays open. And a theorem about a class has to be usable for a goal about a known type such as `Rat`.
- [[elabcode-abstraction-layer]]: The idea behind it (2026-08-11): programs that write programs shouldn't touch kernel terms, but a small syntax tree that a normal function can read. Turning a term into the tree and back should give the same term.

## From the audit of 2026-12-24

- 261 files imported the old `tactic.hthr`. Its helper modules `snapshot_query`, `reflect`, `fact_request` and `relation_context` are gone too.
- 28 files in `lib/std/tactic` hold proved parts that no tactic uses. Where each belongs: `arith/cutsat/*` [[omega-dark-grey-shadows]]; `arith/norm_num` [[norm-num-float-values]]; `cc/simp*` [[simp-tactic]]; `cc/{hgrind_core,dag_grind,forest_cc*,incremental_grind*,egraph_conflict}` and `sat/{cdcl*,lrat}` [[grind-port]]; `cc/set_tactic` [[sets-tactic]]; `core/mono*` [[mono-failure-under-upcast-cost]]; `core/wlog` [[wlog-tactic]]; `core/{proof_context,quotation,reflect_kit,same}` here.
