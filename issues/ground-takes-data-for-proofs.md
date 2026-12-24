---
title: "`ground` mixes up data and claims over an abstract type"
status: open
labels: [tactics,ground]
area: tactics
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

A listed rule with two variables of the same abstract type is only used at one of them:

    import std::num;
    import std::tactic::ground;
    theorem t<S>(f: S → S → Nat, rule: ∀ x, y: S, f(x, y) = 3, m, n: S): f(m, n) = 3 { by ground(rule) }

`ground` can't prove `f(m, n) == 3`. It lists `f(m, m) := 3`. With `struct S { a: Nat }` in
place of `<S>` it works. With `rule(m, n)` it works too.

The cause is `claims` in `crates/elab-v2-arena/src/tactics/ground/learn.rs`. A type that is a
variable counts as a claim, since it could be a proposition. So `m: S` is a known fact, and
`∀ x: S, …` is an implication with a known condition, which is filled with `m`. In `equation_from`
such an `x` becomes a condition instead of a variable. A struct with a hidden proof, such as

    struct Multiset<A: Compare> { elems: List<A>, sorted: ∥Sorted(elems)∥ }

counts as a claim in the same way, because one of its two fields is one. So a rule such as

    theorem count_add<A: Compare>(m, n: Multiset<A>, a: A): (m + n).count(a) = m.count(a) + n.count(a)

never fits, and `m + n = n + m` needs `ground(count_add(m, n, a), count_add(n, m, a))` instead
of `ground(count_add)`.

The other way round, an `x < y` of a class isn't taken for a claim, since its head is a field of the
dictionary. So this fails too:

    import std::algebra::order;
    import std::tactic::ground;
    theorem u<A: Order>(x, y: A, b: Bool, h: b = false ∧ y < x): y < x { by ground() }

And an `∃` in scope that has nothing to do with the goal gets in the way, because its witness is such a value too:

    theorem v<A>(x: A, s, t: List<A>, h: ∃ a: A, Mem(a, s), le: ∀ a: A, Mem(a, s) → Mem(a, t), b: A, m: Mem(b, [x, ..s])):
        Mem(b, [x, ..t])
    { by ground(le(b)) }

Without `h` this checks. With it, `ground` can't prove `h.witness == x`: it set `b := h.witness`.

A likely repair for the first: what the rest of the statement mentions is a variable, whatever its type is. A
proof is hardly ever mentioned by what follows it.

It was found in `lib/std/finite`, where every law is about values of an abstract type. The proofs there
name the instances, which stays correct when this is repaired, only longer than it has to be.

## Done when

`t`, `u` and `v` check, `Multiset::add_comm` is `ext(λ a => by ground(count_add))`, and the proofs in
`lib/std/finite` that name instances only because of this are shortened.
