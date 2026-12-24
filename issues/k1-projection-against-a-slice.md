---
title: The kernel evaluates a field of a call instead of unfolding it
status: open
labels: [kernel,performance]
area: kernel
created: 2026-12-24
updated: 2026-12-24
---

Comparing a field of a record that a function returns with the call that the field holds runs out of kernel steps, if the call can be computed further.

```
import x86::Arith::Crypto::Words;
import x86::Base::Bits;

theorem t(abef, cdgh: Bits(128)): (HashState::ofRegisters(32, abef, cdgh)).a == Bits::lane(abef, 32, 3) { Refl() }
```

`ofRegisters` is `HashState(a = Bits::lane(abef, w, 3), …)`, so one unfolding and one projection give the right side. The same theorem with `w: Nat` in the place of 32 checks at once, because then the lane can't be computed.

What I think happens, from reading `Checker::unlike` (`crates/k1-arena/src/calls.rs`) and `as_applied` (`value.rs`): the two sides unfold one at a time, the newest definition first, as long as both are calls of a definition. A projection isn't one, so the loop ends at once and both sides are evaluated. `Bits::lane` at a known width then goes down to a word made of its 32 bits, each a long expression in the variable.

A field read from a call could count as a call too: unfold the definition under the projection until a constructor appears (`as_made` does that already), take the field, and go on comparing.

`Sha256::twice_is` ran out in a similar place: `ShaOp::apply(old, x, k, ShaOp::sha256rnds2)`, whose unfolding is a `match` on a constructor, against the arm's call. It may have the same cause, one step of `match` in the place of a projection. I haven't checked that.

## Workarounds

State the fact with a parameter in the place of the width or of the function, and apply it. `lib/x86/Thread/ShaRounds.hthr` has two marked with this issue. `Ymm::of_whole` (`lib/x86/Thread/Vecs.hthr`) and the theorems about any function in `lib/x86/Thread/Insn/VecRecipes.hthr` are there for the same reason.

## Done when

The theorem above checks, and the two marked workarounds are gone.
