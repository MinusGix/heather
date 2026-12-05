---
title: induct on an owned fn's lifted loop is refused when its body reads xs[i] under the loop test's bound
status: open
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

## Related
- [[owned-behavioral-proof-ergonomics]]
- [[foreign-binary-contracts]]
