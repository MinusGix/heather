---
title: "Proofs about programs up to silent steps: rw along Eutt, simplify, and coinduction"
status: open
labels: [tactics, coinduction, itree, lost-in-cutover]
area: tactics
created: 2026-11-03
updated: 2026-12-24
blocked-by: [eutt-iteration-and-io-reading, codata-up-to-friends-round-2]
---

Programs with effects are proved equal "up to silent steps" (`Eutt`, `lib/std/codata/coitree/eutt.hthr`, 36 theorems). Such a proof is by
hand today: `Eutt::trans(…, Eutt::tau_cong(…), Eutt::bind_ret_l(…))`, with every program written out. The old `rewrite` worked along `Eutt`,
under `bind`, `map`, loops and the reading of a world.

```heather
theorem t<R>(E: Events, t, u: CoTree<R>(E), h: Eutt<R>(E, t, u)): Eutt<R>(E, CTau(E, t), CTau(E, u)) {
    rw(h);
    Eutt::refl(E, CTau(E, u))
}
```

    error: rw takes proofs of `=` and `≈`, and this proves `Eutt<R>(E, t, u)`

## Wanted

1. **`rw` along `Eutt`.** Either `Eutt` becomes the `≈` of its type through an instance of `Setoid`, or `rw` takes any relation that has `refl`, `trans`
   and registered theorems. Then `register rw Eutt::tau_cong;`, and the same for `bind`, `map` and `iter`.
2. **Simplify both sides**: laws of `bind`, silent steps dropped, one round of a loop opened. That is [[simp-tactic]] with a set of laws.
3. **Proofs that go on forever**: set up the relation, and leave one goal for each kind of step (result, silent step on either side, effect), with the
   claim itself usable under `bind` ([[codata-up-to-friends-round-2]]). In Coq these are `ecofix`, `ebind`, `estep`.
4. If both programs go round their loop together, prove it by induction on the number of rounds.

Done when `CoTree::iter`'s laws and one program (`cat` against its source) are proved with these, shorter than by hand.
Minus, 2026-11-03: "if there's an annoying part, it can be automated away".

The text before the move to K1: `git show legacy-final-2026-12:issues/eutt-tactics.md`.

## From merged issues

- [[eutt-rewrite-iteration-evidence]]: The loop rules need `iter` and `rec` to respect `Eutt` in their body, point by point. Reading a program against a world takes `Eutt` programs to `Eutt` readings of another type, so the relation changes its type on the way.
