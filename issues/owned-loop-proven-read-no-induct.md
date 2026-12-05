---
title: induct on an owned fn's lifted loop is refused when its body reads xs[i] under the loop test's bound
status: closed
labels: [ownership,tactics,proofs,loops]
area: heather-in-heather
created: 2026-12-05
updated: 2026-12-05
---

An `owned fn` loop that reads its buffer with the proven word-index read
`s[i]` (`s.at(i.toNat())`, its bound from the loop test `i < s.len_u64()`)
compiles, but functional induction on its lifted loop is refused, so its
behaviour cannot be proved by `induct f::run(…)` / `induct_grind()`:

```
owned fn scan_at(s: List<u8>, c: u8, n: u64) → u64 {
    let mut i: u64 = 0;
    while i < n && i < s.len_u64() decreases (n - i).toNat() {
        if s[i] == c { break; }
        i += 1;
    }
    i
}

theorem scan_at_le(s: List<u8>, c: u8, n, i: u64, h: i <= n): scan_at::run(s, c, n, i) <= n {
    induct scan_at::run(s, c, n, i); all_goals { bv_omega }
}
// error: `induct scan_at::run(…)` needs the induction principle
// `scan_at::run::induct`: its branch equations were not built: the generated
// `scan_at#run::True::True::True` was refused (…)
```

The branch under the read is the one whose test mentions the read's bound
proof (the `&&`'s second conjunct), so the branch equation presumably
fails to abstract it. Writing the read total, `s.nth(i.toNat()).unwrap_or(0)`,
makes `induct` work (four arms, the tests as propositions), which is what
`examples/owned-native/dropin.hthr`'s `memchr8` does; the default is never
read there, but the native code keeps the guard the total read compiles to.

Wanted: the branch equations (and so `::induct`) for a lifted loop whose
body reads `xs[i]` / `xs.at(i)` under the loop test's bound, so the
idiomatic spelling of a scanner is also the provable one.

## Resolution

`induct f::run(…)` and `induct_grind()` reach a lifted loop whose body reads
`xs[i]` under the loop test's bound, with a single test or an `&&` test, and
under a read-modify-write `xs[i] := xs[i] + 1`
(lib/_tests/lang/ownership/owned_loop_read_induct_tests.hthr).
`examples/owned-native/dropin.hthr`'s `memchr8` now reads `s[i]`, and its
`run_spec` is still axiom-free. Several things refused the principle:

- **Goal-world scoping** (`goals.rs`). An opaque goal's binding kept its
  context and type in the goal world, so a goal that mentioned an earlier
  `#proved` slot was off by the slot's depth. It is now strengthened out of
  the world, which fixes the principle's "no instance for `Decide<P>`".
- **The test's evidence** (`function_induction.rs`). It is bound by an
  applied typed λ, not a `let`. The elaborator sees through a `let`
  alias, so a read's bound proof was spelled over the evidence term in the
  arm and over the binder in the case, and the kernel did not convert the
  two.
- **The induction hypothesis's proof arguments** are rewritten only at
  the constructors, not with the case's hypothesis renamings, so a write
  loop's `buf.put(i, …, h := f#found_2(…, h2))` reads the equation's name.
- **The case's hypothesis names**: a later test's type is read after
  earlier renamings, so the read's hypothesis is `h3`, not `h4`.
- **`lift_found`** (`measure.rs`) also lifts a read under an `==` test
  (`decide_bit<s[i] == c>`, a `TyKind::Eq`), not only an `OfExpr` one.
  Otherwise each copy of the loop searched its own proof, and the serial
  replay's obligation was NotConvertible.
- **Spelling** (`display.rs`, `declarations.rs`, `access.rs`). The
  qualified speller writes a solver argument `name := …`, so `omega`'s
  re-parsed atoms keep `at`'s proof. Each lifted `f#found_N` proof gets an
  alias under `f::found_N` as soon as it is declared, because a later
  found proof can read it. It is designated once the declaration is done.
  The alias also resolves for a type's member (`WordMap::shift_at::induct::found_1`),
  whose qualifier did not reach it in a `decreases` query's scope
  (`name_lookup.rs`).

Not covered: `induct_grind()` on a word bound such as `f::run(…) <= n` stalls,
as it does for a loop with no read; prove those by `induct …; all_goals { bv_omega }`.

## Related
- [[owned-behavioral-proof-ergonomics]]
- [[foreign-binary-contracts]]
