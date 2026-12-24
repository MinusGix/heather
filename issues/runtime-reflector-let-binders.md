---
title: runtime fn: the reflector reads lets substituted, not as binders
status: closed
labels: [runtime,tactics,sharing]
area: heather-in-heather
milestone: [hih-native-heather]
created: 2026-12-03
updated: 2026-12-24
---

`owned fn` declarations now keep each computational `let` as a kernel
redex `(λ x. body)(v)` (`DynamicScope::let_redexes`,
docs/language/let-and-blocks-design.md §12), and `owned`'s reflector reads
it with `tactic::redex`, so a value bound once is reflected once.
`runtime fn` does not take that mode: its reflector (`rt`) matches the
substituted shapes, and under binders it refuses
`lib/_tests/native/runtime/runtime_program_tests.hthr`'s local buffers
(`let buf = [0; 4096]` read as a call of the ordinary fn `replicate`) and
`runtime_held_call_tests.hthr`'s field read before a call (`Tally::kept`).
`crates/elab/src/host.rs` (`elab_prefixed`) turns the mode on for the
`owned` prefix only, and a lifted `while` keeps its body above the test
outside it (`Lift::tested_body`, crates/elab/src/loops.rs).

Wanted: `rt` peels redexes as `owned`'s `peel_lets` does, then the
prefix check in `elab_prefixed` goes (or becomes a generator opt-in). The
same duplicated-read and run-twice hazards as
[[owned-callees-not-in-program]] and [[owned-reflector-let-sharing]]
apply to `runtime fn` until then.

## Log

- 2026-12-24: Closed: this can't come up any more. How the old translation saw a let; equal values now get one number. docs/native/compiler-design.md §6 and §7
