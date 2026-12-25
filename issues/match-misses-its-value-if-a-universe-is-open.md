---
title: A match doesn't find its value in the goal if a universe is still open
status: open
labels: [elaborator]
area: tactics
created: 2026-12-24
updated: 2026-12-24
---

`match f(x) { … }` in a proof puts each case into the goal in place of `f(x)`. If a type parameter of `f` has a universe that isn't known yet, nothing is replaced, and nothing says so:

```heather
import std::world;

fn same<F>(n: u8, file: File<F>) → Pair<u8, File<F>> { (n, file) }

theorem stays<F: TakesPart>(file: F): (same(1, File { raw: file })).snd.raw = file {
    match same(1, File { raw: file }) { (n, after) => ?goal }
    // goal: same(1, File::mk(file)).snd.raw == file
}
```

With `fn same<F: Send>`, or `F: Type`, the goal is `after.raw == file`, as it should be.

**The same with an instance that is found later.** The type `R` of an opened file only comes from the instance `Files<R>` of the disk. In the first `hgrep_promises` (06caae799, with `Folder { raw: disk }` for the disk) it had to be written, in the statement and in the proof: `Files::find(R = Input<File<R>>, folder, name)` and `started(R = Input<File<R>>, [word, name])`. Without it, `match run(started([word, name]), …)` changed nothing in the goal. And the statement, an `if status = 0 { … }`, wasn't the same as the one that the proof gives, though every part of it was: "type mismatch", at the name of the theorem.

**Why it costs time:** the goal is printed without universes, so what is matched and what stands in the goal look the same.

Related: [[by-rw-refuses-an-open-universe]], [[rw-leaves-a-place-whose-universe-is-open]].

## Done when

Both are found, or the `match` says that its value isn't in the goal and what is still open in it.
