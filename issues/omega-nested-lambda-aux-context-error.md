---
title: "`omega` inside a nested lambda fails transparent `#aux` context check"
status: closed
labels: [bug,elaborator,tactics,omega]
area: tactics
created: 2026-11-30
updated: 2026-12-24
---

Calling `omega` (or `omega(h1, h2)`) inside a nested lambda inside a large
declaration (for example, an `InvAt` field lambda inside a statement-soundness
proof) can fail with an internal elaborator error:

```
error: internal: a named value's context does not check on its own
```

## Where it happens

In `crates/elab/src/declarations.rs:2405-2415`, lifted `#aux` helpers check
whether their captured local context `gamma` and type `ty` check standalone
under `typing::check_local_ctx`:

```rust
let standalone = stats::time_kernel(|| typing::check_local_ctx(&at, 0, Layer::Prog, &gamma, self.policy.fuel)).is_ok()
    && stats::time_kernel(|| self.kernel_check_type(&at, Layer::Prog, &gamma, &ty, &slot.level)).is_ok();
if !standalone {
    if slot.transparent {
        return err("internal: a named value's context does not check on its own", span);
    }
    sigma.entries[slot.slot] = heather_kernel::subst::GlobalEntry::Tm(Rc::new(body));
    originals[slot.slot] = false;
    inline.push((slot.slot, j as u32));
    continue;
}
```

Opaque lifted proofs (`!slot.transparent`) gracefully fall back to inlining
when the enclosing lambda's local context came from checking direction (or
fails `check_local_ctx` standalone). `omega` lifts its atom list as a
**transparent** `#aux` slot (`slot.transparent = true`), which hits the hard
internal error instead of inlining.

Hit repeatedly while writing `lib/lang/ownership/sound_write.hthr`
(`inv_write_refer_agree`, `write_sound`).

## Workaround

Extract the arithmetic step into a tiny top-level lemma (e.g.
`nat_lt_lt`, `nat_lt_add_r`, `nat_lt_eq_ne`) so `omega` elaborates in a flat
top-level context.

## What would fix it

Either:
1. Inline `slot.transparent` slots too when `!standalone` (just as opaque
   lifted proofs already do, substituting `body` into `sigma.entries[slot.slot]`), or
2. Identify why the nested lambda's `gamma` fails `typing::check_local_ctx`
   and normalize/repair the captured context when lifting.

## Done when

`omega` / `omega(...)` inside a nested lambda in checking position elaborates
and checks without hitting `"internal: a named value's context does not check
on its own"`, with a regression test in `lib/_tests` or `crates/elab/tests`.

## Log

- 2026-12-24: Closed: done. omega under a lambda works, and no helper definition is lifted out of the context any more. crates/k1-omega/src/replay.rs; I ran: theorem t(a: Nat): ∀ b c: Nat, a < b → b < c → a < c { λ b c h g => by omega }-style probe, and it checks
- 2026-12-24: Closed: done. omega under a lambda works, and no helper definition is lifted out of the context any more. crates/k1-omega/src/replay.rs; I ran: theorem t: ∀ a, b: Nat, a < b → a <= b { λ a b h => by omega } and it checks
