---
title: Holes are not filled from a hypothesis after a match on a computed value
status: open
labels: [elaborator]
area: language
created: 2026-12-24
updated: 2026-12-24
---

Named arguments are fine, and the same call with `_` for them fails. The match is on a call, and
`generalizing` replaces that call in the type of `ok` only after `chosen` is unfolded.

```heather
import std::core;
import std::core::bool::{ impossible_ft };
import std::num::nat;

struct Kept {
    ok: Bool,
    n: Nat
}

fn both(a, b: Bool) → Bool {
    match a {
        true => b,
        false => false
    }
}

theorem both_true(a, b: Bool, h: both(a, b) = true): Pair<a = true, b = true> {
    match a generalizing (h) {
        true => (Refl(), h),
        false => impossible_ft(h)
    }
}

fn less_one(n: Nat) → Option<Nat> {
    match n {
        Zero => None,
        Succ(m) => Some(m)
    }
}

fn small(k, m: Nat) → Bool { both(leb(k, m), leb(m, 9)) }

fn chosen(k, m: Nat) → Kept {
    match less_one(k) {
        None => Kept::mk(false, 0),
        Some(j) => Kept::mk(both(small(j, m), small(m, k)), j)
    }
}

theorem named(k, m: Nat, ok: (chosen(k, m)).ok = true): small(m, k) = true {
    match e: less_one(k) generalizing (ok) {
        None => impossible_ft(ok),
        Some(j) => (both_true(small(j, m), small(m, k), ok)).snd
    }
}

theorem inferred(k, m: Nat, ok: (chosen(k, m)).ok = true): small(m, k) = true {
    match e: less_one(k) generalizing (ok) {
        None => impossible_ft(ok),
        Some(j) => {
            let t := both_true(_, _, ok);
            t.snd
        }
    }
}
```

`named` checks. `inferred` says "type mismatch" at its own name. In a longer proof the message is
`expected: small(m, k) == true, found: ?2 == true` at the use of `t.snd`.

If the match is on a variable, both check. So the holes are looked for in the type of `ok` as it was before the
match, where the match in `chosen` is still stuck.

Whether it works also depends on what is around it. In `lanes_right` of
`lib/native/machine/lanes/chosen.hthr` it worked until the match before it had two more cases. So it
probably runs into the limit on steps for a guess (`TRIAL` in `crates/elab-v2-arena/src/calls.rs`), and the
error should say that.

Where it is worked around: `choose_logic_right` in `lib/native/machine/lanes/chosen.hthr` names both sides.

Done when `inferred` checks, or its error says what to write.
