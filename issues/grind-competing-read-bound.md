---
title: Preserve a proven read’s bound in grind_using when another witness is in scope
status: open
labels: [tactics,grind,proofs]
area: tactics
milestone: [lang-proof-modularity]
created: 2026-12-12
updated: 2026-12-12
---

Adding a local proof of the index bound can break a successful `grind_using`
proof about a list read. The failing call reports that the tactic returned an
argument of type `at(s, i) = c` where `at(s, i) = ?17` was expected.

## Reproducer

Save this as `grind_bound.hthr` and run
`heather check --limits dev --cache --kernel-workers 1 --deny-axioms grind_bound.hthr`.

```heather
import logic; import nat; import option; import list; import tactics;

theorem at_is_nth(s: List<Nat>, i: Nat, h: i < s.len()):
    s.at(i, h := h) = s.nth(i).unwrap_or(0) {
    rewrite(s.at_nth(i, h), refl)
}

theorem competing_bound(s: List<Nat>, i, c: Nat, h: i + 1 <= s.len(),
    hit: s.at(i, h := omega) = c): s.nth(i).unwrap_or(0) = c {
    let lt: i < s.len() = omega;
    by grind_using(["at_is_nth"], [])
}
```

Removing only `let lt` makes the proof check. Both outcomes were reproduced
with the release CLI. The failure also occurs with a word index in the
original `memchr8::run` proof in `examples/owned-native/dropin.hthr`.

## Why the proof argument matters

`List::at` takes an ordinary proof of its bound. Another witness of the
same proposition may produce a read that the kernel distinguishes from
the original. Check which witness the matcher captures from `hit` and
which one is used when reconstructing the equality. The example now
uses an implicit bound in `at_is_nth` and infers it from the branch's
read by transitivity.

## Done when

Both versions above check under `--deny-axioms` and a regression test covers
the competing bound. Preserve the kernel's treatment of ordinary proof
arguments. See [[owned-behavioral-proof-ergonomics]] for the loop proof.
