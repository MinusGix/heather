---
title: Returning for-loop writes a semantic image the cache rejects (duplicate designed access path)
status: closed
labels: [cache,loops]
area: infrastructure
created: 2026-12-01
updated: 2026-12-24
---

A module whose only function has a `for` loop that `return`s from inside it
writes a semantic image the cache then refuses on the next run:

```
cache: stored module `m` is unusable (semantic image was rejected: invalid
module-image structure: duplicate designed access path) — rebuilding
```

Minimal reproduction (no `&mut`, no return tuple, nothing but the loop):

```heather
import logic; import bool; import nat; import list; import option; import tactic;

fn sum_until(acc0: Nat, seen: Nat, xs: List<Nat>) → Bool {
    let mut acc = acc0;
    for x in xs {
        if x = 0 { return Bool::False }
        acc := acc + x;
    }
    Bool::True
}
```

Run `heather check --cache` twice: the second run rebuilds every time. The
same loop without the `return` replays fine. The decoder
(`crates/elab/src/module_image.rs`, the `DeltaEvent::Access` arm) refuses an
image that records one designed access path twice; the returning loop's
lifting (`loops.rs`, the designations in `declarations.rs`'s family loop,
`f::run::body` and friends) presumably designates the same path twice in one
module. Correctness is unaffected (the module is re-elaborated), but every
such module pays a cold elaboration on each cached run.

Found while writing `lib/_tests/lang/return_tuples_tests.hthr`
([[named-dependent-return-tuples]]), whose `sum_until` hits it.

## Log

- 2026-12-01: Same refusal, another trigger: a prefix generator (`owned fn`, or a generator that publishes nothing) over a function whose `while`/`for` is lifted (`f#run`), no `return` needed — logged on [[module-image-rejected-on-replay]] (2026-12-01). Likely the same repeated designation of the lifted loop's names.
- 2026-12-24: Closed: this can't come up any more. The stored list of access paths doesn't exist; stored modules read back. crates/k1-store/tests/fuzz.rs, seeded_round_trips; crates/k1-modules/tests/project.rs, tactic_cache_rejects_corrupt_counts. A second run over lib/std has no miss
