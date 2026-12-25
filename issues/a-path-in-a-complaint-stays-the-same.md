---
title: Prove that a path stays what it was while others are added
status: open
labels: [library,proofs]
area: heather-in-heather
created: 2026-12-25
updated: 2026-12-25
---

`each_path` ([paths.hthr](../lib/std/world/paths.hthr)) keeps the paths that wait in a vector, and tells which folder couldn't be read by looking at its place there again, after what is in it was added. `Paths::look` in [paths_right.hthr](../lib/std/world/paths_right.hthr) says the same, so `each_path::gives` is true whatever stands there then.

**What is missing** is the theorem that it is the path that was opened:

```heather
theorem Paths::stays(paths: Paths, disk: D, at, size: u64, fits: at.toNat() + size.toNat() <= paths.bytes.len.toNat()): {
    let was := paths.path(at, size);
    let _ := paths.open(&mut disk, at, size);
    paths.path(at, size) = was
}
```

`push_items` says that a `push` only adds an item at the end, if the vector is `Countable`, and a full one stays as it is. Then it goes through four loops: the bytes of the name, those of the folder, the entries of a row, the rows. For the last two, a rule for `for x in &mut source { … }?` that says "what each round keeps holds at the end" would be of use elsewhere as well.
