---
title: "`ground` gives a proof that the kernel refuses, for an `if` whose branches use its proof"
status: closed
labels: [bug, tactics]
area: language
milestone: [none]
created: 2026-12-24
updated: 2026-12-24
---

"K1 rejected declaration", and nothing else, at the end of `push_stays`. The branches of `push` use the proof `free`. In [raw_vec.hthr](../examples/compiler-sketch/raw_vec.hthr) it is written without that, and checks.

```heather
import std::word;
import std::std;
import std::memory::slots;

// What Rust has: a block, how many of its places are used, and how many there are.
struct RawVec<A> {
    room: ℕ,
    slots: Slots<A, room>,
    len: ℕ,
    fits: len <= room,
}

namespace RawVec<A> {
    fn with_room(n: ℕ) → RawVec<A> { RawVec { room: n, slots: Slots::new<A, n>(), len: 0, fits: by omega } }

    // A larger block with the same items. This is the only place that asks for memory.
    fn grow(self: RawVec<A>) → RawVec<A> {
        have fits := self.fits;
        let more := self.room + 4;
        RawVec {
            room: self.room + more,
            slots: Slots { slots: self.slots.slots ++ replicate(more, None), size: Squash::mk(by ground(len_append, len_replicate, self.slots.has_size)) },
            len: self.len,
            fits: by omega,
        }
    }

    fn put(self: RawVec<A>, x: A, free: self.len < self.room) → RawVec<A> {
        let mut slots := self.slots;
        slots.set(self.len, x, free);
        RawVec { room: self.room, slots: slots, len: self.len + 1, fits: by omega }
    }

    theorem grown(self: RawVec<A>): self.grow().len < self.grow().room {
        have fits := self.fits;
        have enough: self.len < self.room + (self.room + 4) := by omega;
        enough
    }

    fn push(self: RawVec<A>, x: A) → RawVec<A> {
        if free: self.len < self.room { self.put(x, free) } else { self.grow().put(x, self.grown()) }
    }
}

// As long as there is room, nobody is asked for memory.
theorem push_stays<A>(v: RawVec<A>, x: A, free: v.len < v.room): v.push(x).room = v.room ∧ v.push(x).len = v.len + 1 {
    by ground(RawVec::push, RawVec::put, free)
}
```

Perhaps the same as [[ground-after-loop-eq-of-a-loop-that-leaves]].

## Done when

`ground` proves `push_stays`, or says that it can't. A proof that the kernel refuses is always a mistake of the tactic, and the message says so.

## Done

`push_stays` checks as it is written above. There were four mistakes, and each could give a proof that the kernel refuses:

1. **`if h: c` where a branch uses `h`.** `h` is about `c`, so `c` can't be replaced alone. `ground` did it. Now it waits until `c` is `true` or `false`, and then gives the branch its proof.
2. **A value whose type mentions what is replaced.** In `Place { at: a, inside: h }: Place(len(xs))` the length has to stay when something else in the call changes. `ground` asked only for variables, not for calls. Such calls became frequent when [`xs[i]` got its proof in bars](any-two-proofs-in-bars.md).
3. **A law or a rule instead of an equation** (`m(x) = x`, or the number of a word) didn't ask at all whether its place may change. That gave "the rules rewrite without end", or no answer until the fuel was gone.
4. **`then =`** took a term that stands only where it has to stay for one that is gone, and used the same equation for ever.

The cases are in `crates/k1-cli/tests/bars.hthr`. The whole library takes as long as before.

What `ground` still can't prove, but says so: [a branch that numbers rule out, and an equation in the place of a type](ground-cannot-follow-a-value-whose-type-changes.md).
