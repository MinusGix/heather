---
title: A module's first tactic can run out of steps before it starts
status: closed
labels: [elaborator,diagnostics]
area: language
created: 2026-12-22
updated: 2026-12-24
---

With `std::num` imported, a tactic name that doesn't exist is reported as a
proof that ran out of steps:

```
import std::core;
import std::num;
theorem p(a: Nat): a == a = by nonsense;
```

gives `tactic kernel: ran out of steps before deciding the goal`, pointing at
the whole theorem. Without the imports the message is right: ``unknown tactic
`nonsense` ``, pointing at the name.

`by decide`, `by grind` and `by bool_taut` hit this in a file that imports
only `std::core` and `std::num`, and the message sends the author looking for
an expensive proof.

## Cause

The first tactic in a module copies every declaration loaded before it into
the tactic kernel (`sync_tactics_env` in
`crates/elab-v2-arena/src/omega.rs`). It adds each with `GAS`, though
`replay` in the same file uses `CERTIFICATE_GAS` because "declarations before
this one can have certificates". One costly definition in the imports, and
every tactic after it fails with this message.

So it isn't only about names that don't exist. A `by rw` that passes in its own
module can fail when the same file is loaded after others. That happened in the
corpus test `k1_in_k1`, and in two that `crates/k1-cli/tests/library.rs` has
since replaced, when files without tactics got their first `by rw`. In `k1_in_k1` the error was `Depth`,
which may need more than gas.

Using `CERTIFICATE_GAS` there gave the right message for the example above. The
suite has not been run with it.

## Log

- 2026-12-24: Closed: done. A tactic that does not exist is reported by name in a file with imports too. Tried on 2026-12-24 with the current checker: `by nonsense` with `std::num` imported prints ``unknown tactic `nonsense` `` at the name. crates/elab-v2-arena/src/tactics.rs
