---
title: A comparison that had to wait fails with "type mismatch" at the whole theorem, without its sides
status: open
labels: [elaborator,diagnostics]
area: language
created: 2026-12-24
updated: 2026-12-24
---

```heather
import std::data::lanes;

fn prefix(xs: List<u64>) → u64 {
    let mut total = 0;
    let mut sums = 0;
    for x in xs { total := total + x; sums := sums + total; }
    sums
}

theorem prefix_found(xs: List<u64>, fits: len(xs) < pow(2, 64)): ∃ fast: Sigma(λ(_: u64) => u64), Loop::run(prefix::loop, (xs, (0, 0))) = fast {
    ⟨_, Loop::each_widened(by omega, xs, fits, Widened::both(Widened::add(Gives::of(4, _, _), 0), Widened::add(Gives::of(4, _, _), 0)))⟩
}
// error: type mismatch          (at `theorem prefix_found …`, the whole line)
```

The refusal is right: `sums` looks at `total`, and `Widened::both` is for two things that don't look at each other. But the message says neither where nor what.

The comparison `?one'(i, s.snd, h) = s.snd + (s.fst + x)` can't be solved when it comes up, so it waits (`wait` in `crates/elab-v2-arena/src/solve.rs`). At the end `match_waiting` tries it once more, and the error from there has no place and no sides.

## Wanted

- An equation that waits remembers the expression that asked for it, and the message is shown there.
- The message has both sides, as other mismatches have. Here: `?one'(i, s.snd, h)` may only use `i`, `s.snd` and `h`, and `s.snd + (s.fst + x)` uses `s.fst`.

*Way around:* give the bodies by name, `Widened::both(one := …, one' := …, …)`. Then the place is right, but the sides are still missing.

## Done when

The error above points into the proof and names `s.fst`.
