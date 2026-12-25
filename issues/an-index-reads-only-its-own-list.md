---
title: "`ys[i]` accepts a place of another list, if the number is still inside"
status: closed
labels: [elaborator,ergonomics,design]
area: language
created: 2026-12-25
updated: 2026-12-25
---

`Index(xs)` is a number that is inside `xs` ([the design](../docs/library/index-design.md#4-the-trap-still-inside-and-another-item)). After an insertion in front, the number is still inside, and another item stands there:

```heather
fn still_inside(xs: List<ℕ>, i: Index(xs)) → ℕ {
    let now := xs.insert(xs.first_gap(), 0);
    now[i]                                      // checks, and reads the item before
}
```

It checks because the library can only say how `i` becomes a number (`Operator::Position`), and then `omega` proves that the number is inside. The rule that one wants is another one, and it can be written:

```heather
instance<A, xs: List<A>> Operator::Index<List<A>, Index(xs), A> {
    within := λ ys i => ys = xs,
    get := λ ys i h => at(xs, i.at, i.inside)
}
```

But with that each `xs[i]` is refused: "nothing here shows that this position is in range: unsupported goal or hypothesis (expected linear Nat arithmetic)". `in_range` in `crates/elab-v2-arena/src/operators.rs` asks only `omega`, and the claim is `xs = xs`.

## What repairs it

An equation whose sides are the same needs no tactic. In `in_range`, before the call of `omega`:

```rust
if let Id(ty, a, b) = self.a.get(bound) && ty != E::NAT && self.peeked(|el| Ok(el.equate(a, b).is_ok()))? { return self.a.put(Refl(ty, a)) }
```

Tried on 2026-12-25 in a scratch build. With it and the instance above in place of `Operator::Position`, `find.hthr`, `insert.hthr` and `graph.hthr` in `examples/index-sketch` check without another change, and `still_inside` is refused. The rest of the library wasn't checked with it.

The message then has to be a better one, such as: "`i` is a place in `xs`, and this is `now`. `i.follow()` is the same place there."

## Done when

`still_inside` is refused with such a message, and the sketch checks.

## Log

- 2026-12-25: Done (Minus agreed, question 252). `in_range` takes an equation between two containers if both sides are the same by computing, and says otherwise which list the position is for, and that there is `i.follow()`. The type is in `lib/std/data/list/index.hthr`, and the whole library checks. The refusals are in `crates/k1-cli/tests/words.rs`, `positions_belong_to_one_list`.
